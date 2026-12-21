#![feature(decl_macro)]
#![allow(clippy::new_without_default)]

use std::{
    env,
    path::{Path, PathBuf},
    process::ExitCode,
};

use crate::{
    diagnostics::{DiagCtxt, Emitter, Level},
    package::Loader,
    source_map::SourceMap,
};

pub mod ast;
mod codegen;
mod diagnostics;
mod eval;
mod hir;
mod index;
mod lexer;
mod mir;
mod package;
mod parser;
mod source_map;
mod span;
mod symbol;
mod tcx;
mod token;
mod ty;
mod typeck;

/// Prints the diagnostics in `dcx` and the "aborting" summary. Returns whether there were
/// errors.
fn report(dcx: &DiagCtxt, source_map: &SourceMap) -> bool {
    let emitter = Emitter::stderr(source_map);
    let (errors, warnings) = (dcx.count(Level::Error), dcx.count(Level::Warning));
    for diag in dcx.take() {
        eprint!("{}", emitter.render(&diag));
    }
    if let Some(summary) = emitter.render_summary(errors, warnings) {
        eprint!("{summary}");
    }
    errors > 0
}

/// Runs `f` on a thread with a large stack. The compile-time evaluator recurses on the Rust
/// stack, several frames per call in the program it runs, so deep recursion in that program
/// needs far more than the default.
pub fn with_big_stack<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> R {
    const STACK_SIZE: usize = 1 << 30;
    std::thread::Builder::new()
        .stack_size(STACK_SIZE)
        .spawn(f)
        .expect("couldn't start the compiler thread")
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}

fn main() -> ExitCode {
    with_big_stack(compile)
}

fn default_sysroot_path() -> PathBuf {
    env::var("OCHRE_SYSROOT_PATH")
        .map(PathBuf::from)
        .unwrap_or_else(|_| {
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("..")
                .join("sysroot")
        })
}

#[derive(clap::Parser)]
struct Args {
    #[clap(long = "hir")]
    print_hir: bool,

    /// Print each type-checked function's locals with their types.
    #[clap(long = "types")]
    print_types: bool,

    /// Print each function's MIR.
    #[clap(long = "mir")]
    print_mir: bool,

    /// Print the program's LLVM IR.
    #[clap(long = "emit-llvm")]
    emit_llvm: bool,

    /// Build an executable here, with `clang`.
    #[clap(short = 'o')]
    output: Option<PathBuf>,

    /// Build an object file with `-o`, to link elsewhere, rather than an executable.
    #[clap(short = 'c')]
    object: bool,

    /// The LLVM target triple to compile for, as `riscv64-unknown-none-elf`; the host by
    /// default. With an OS of `none`, the program is freestanding.
    #[clap(long)]
    target: Option<String>,

    /// An argument for `clang` when building with `-o`, as `--clang-arg=-mcmodel=medany`
    /// or `--clang-arg=start.S`. Can be given more than once.
    #[clap(long = "clang-arg", allow_hyphen_values = true)]
    clang_args: Vec<String>,

    #[clap(long, default_value_os_t = default_sysroot_path())]
    sysroot: PathBuf,

    input: PathBuf,
}

/// `ochrec [--hir] [--core path] [file]`: compiles `file` (default `test.oc`) as far as the
/// compiler goes, reporting any errors. Prints the values of globals and the layouts of
/// types, or with `--hir`, the HIR with every name's resolution.
fn compile() -> ExitCode {
    let args = <Args as clap::Parser>::parse();

    let mut source_map = SourceMap::new();
    let dcx = DiagCtxt::new();
    let mut read = package::read_file;
    let mut loader = Loader::new(&mut source_map, &dcx, &mut read);
    let program = match loader.load_program(Path::new(&args.input), &args.sysroot) {
        Ok(program) => program,
        Err(msg) => {
            eprintln!("error: {msg}");
            return ExitCode::FAILURE;
        }
    };

    // Statements skipped by error recovery would show up as names that can't be found, so
    // stop here rather than report those too.
    if dcx.has_errors() {
        report(&dcx, &source_map);
        return ExitCode::FAILURE;
    }

    let hir = hir::lower(&program.root, &program.deps(), &program.imports, &dcx);
    if args.print_hir {
        let failed = report(&dcx, &source_map);
        println!("-------------------");
        print!("{}", hir::pretty::print(&hir));
        if failed {
            return ExitCode::FAILURE;
        }
    }

    // Evaluating code with unresolved names would only add errors about the same mistakes.
    if dcx.has_errors() {
        report(&dcx, &source_map);
        return ExitCode::FAILURE;
    }

    let target = match &args.target {
        Some(triple) => match tcx::Target::from_triple(triple) {
            Ok(target) => target,
            Err(msg) => {
                eprintln!("error: {msg}");
                return ExitCode::FAILURE;
            }
        },
        None => tcx::Target::host(),
    };
    let mut tcx = tcx::TyCtxt::new(&hir, &dcx);
    tcx.target = target;
    let summary = tcx.check_file();
    if report(&dcx, &source_map) {
        return ExitCode::FAILURE;
    }
    print!("{summary}");

    if args.print_types {
        println!("-------------------");
        print!("{}", tcx.types_summary());
    }
    if args.print_mir {
        println!("-------------------");
        print!("{}", tcx.mir_summary());
    }
    if args.emit_llvm || args.output.is_some() {
        // A freestanding program, or an object file, starts where it says: there's no C
        // `main` calling `fn main`.
        let entry = args.output.is_some() && !args.object && !target.freestanding;
        let ir = codegen::emit(&tcx, entry);
        if report(&dcx, &source_map) {
            return ExitCode::FAILURE;
        }
        let Ok(ir) = ir else {
            return ExitCode::FAILURE;
        };
        if args.emit_llvm {
            println!("-------------------");
            print!("{ir}");
        }
        let options = codegen::LinkOptions {
            target,
            object: args.object,
            args: &args.clang_args,
        };
        if let Some(out) = &args.output
            && let Err(msg) = codegen::link(&ir, out, &options)
        {
            eprintln!("error: {msg}");
            return ExitCode::FAILURE;
        }
    }

    ExitCode::SUCCESS
}
