// Colors for Quint. mdBook comes with highlight.js, which does not know the language.
(() => {
  hljs.registerLanguage("quint", (hljs) => ({
    name: "Quint",
    keywords: {
      keyword: "module import export from as const var assume type val def pure action run temporal nondet invariant observation if else match and or iff implies all any not",
      literal: "true false",
      type: "int bool str Set List Map Rec",
    },
    contains: [
      hljs.C_LINE_COMMENT_MODE,
      hljs.C_BLOCK_COMMENT_MODE,
      hljs.QUOTE_STRING_MODE,
      { className: "number", begin: /\b(0x[0-9a-fA-F_]+|\d[\d_]*)\b/ },
      { className: "title", begin: /(?<=\b(?:val|def|action|run|temporal|invariant|observation|module|var|const|type)\s+)\w+/ },
    ],
  }));
  // mdBook has run highlight.js before this file.
  for (const code of document.querySelectorAll("code.language-quint")) {
    code.textContent = code.textContent;
    delete code.dataset.highlighted;
    hljs.highlightBlock(code);
  }
})();
