// Syntax highlighting for ```ochre code blocks. mdBook's highlight.js has no Ochre grammar,
// so this registers one and highlights the blocks that it skipped.
(function () {
    if (typeof hljs === "undefined") {
        return;
    }

    hljs.registerLanguage("ochre", function (hljs) {
        const types =
            "u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize f16 f32 f64 f128 " +
            "bool char str type module";
        return {
            name: "Ochre",
            aliases: ["oc"],
            keywords: {
                keyword:
                    "as break const continue defer dyn else enum extern fn for if impl in is " +
                    "let loop match mod mut pub return static struct trait use where while",
                literal: "true false",
                built_in: types + " Self self",
            },
            contains: [
                hljs.C_LINE_COMMENT_MODE,
                // Block comments nest.
                hljs.COMMENT("/\\*", "\\*/", { contains: ["self"] }),
                // Strings, byte strings and C strings.
                {
                    className: "string",
                    begin: /[bc]?"/,
                    end: /"/,
                    contains: [hljs.BACKSLASH_ESCAPE],
                },
                // Characters and bytes, before labels so `'a'` isn't one.
                { className: "string", begin: /b?'(\\.|\\u\{[0-9a-fA-F]+\}|[^'\\])'/ },
                // Labels: `'outer:`.
                { className: "symbol", begin: /'[A-Za-z_][A-Za-z0-9_]*/ },
                // Integer types of any width: `u3`, `i65535`.
                { className: "built_in", begin: /\b[ui][0-9]+\b/ },
                {
                    className: "number",
                    variants: [
                        { begin: /\b0x[0-9a-fA-F_]+(\.[0-9a-fA-F_]+)?(p[+-]?[0-9_]+)?/ },
                        { begin: /\b0o[0-7_]+/ },
                        { begin: /\b0b[01_]+/ },
                        { begin: /\b[0-9][0-9_]*(\.[0-9][0-9_]*)?([eE][+-]?[0-9_]+)?/ },
                    ],
                    relevance: 0,
                },
                // Builtins and module paths: `@sizeof`, `@root`.
                { className: "built_in", begin: /@[A-Za-z_][A-Za-z0-9_]*/ },
                // Attributes: `#[repr(C)]`.
                { className: "meta", begin: /#\[/, end: /\]/ },
            ],
        };
    });

    for (const block of document.querySelectorAll("code.language-ochre")) {
        // highlight.js 10 names this `highlightBlock`; 11 renamed it `highlightElement`.
        if (hljs.highlightElement) {
            hljs.highlightElement(block);
        } else {
            hljs.highlightBlock(block);
        }
    }
})();
