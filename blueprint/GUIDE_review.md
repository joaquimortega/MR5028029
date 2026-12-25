# Guide for reviewers
You are an independent referee. Nobody tells you what is expected to be wrong. Read the pages of the paper (PDF in `literature/`, authoritative; the TeX there is an aid), then the module documents
`blueprint/Mxx_*.md` and the statements in `HormanderBernhardsson/*.lean` (all proofs are still `sorry`; `PointEval/` is vendored from a finished project and is proved: do not review its proofs).
Check, for every statement:
1. **Truth**: is the Lean statement true exactly as written? Index shifts (`n : ℕ` is `n+1` of the paper), signs, constants, junk values (division by 0, `tsum` of a divergent series, integrals of functions that are not
   integrable, `toL2` of a sequence not in `ℓ²`), numerals read as natural numbers, degenerate cases.
2. **Fidelity**: does it say what the paper says? Is something of the paper missing or weaker without being listed in `blueprint/README.md`?
3. **Proof**: is each step of the module document right and complete, with enough detail for an implementer? Recompute the formulas and constants yourself (Python with mpmath/numpy is fine).
4. **Interfaces**: do later modules get what they use? Do the library lemmas that are named exist (`grep` in `.lake/packages/mathlib`, `.lake/packages/TauCeti`, `.lake/packages/AnalysisToolkit`) with fitting hypotheses?
5. **The paper**: mistakes, gaps, misprints in the source, with page.
Rules: do not edit any file except your report `reviews/<name>.md` and temporary files in `scratch/<name>/`. No git commands that write. Lean only through `scripts/lbuild --file scratch/<name>/X.lean` (memory cap and lock), from
the project folder; never `lake` directly, never inside `.lake/packages`. Tests should run in about a minute.
Report: a list of findings with severity (blocking / should fix / minor), each with file, statement and concrete repair; then a list of what you checked and found right. Say what you did not check.
