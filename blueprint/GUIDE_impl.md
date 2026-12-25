# Guide for implementers
Replace the `sorry`s of your file by proofs, following `blueprint/Mxx_*.md`. The statements are frozen: `python3 scratch/check_frozen.py` must report no change. You may add helper lemmas (private, or with a docstring).
If a frozen statement is false, unprovable or has an unused hypothesis, stop on it and report precisely; never weaken it.
No `sorry` left in what you report as done, no axiom, `admit`, `native_decide`, `maxHeartbeats` above 800000, no linter suppression (`set_option linter…`, `have _ := h`, `_h`): fix the code.
Search Mathlib, `.lake/packages/TauCeti` (grep the sources: `exact?` does not see modules that are not imported) and `.lake/packages/AnalysisToolkit/INDEX.md` first. Finished sibling projects (`MR4802989`, `MR2277823`, …) are
read only; you may copy from them with a line that says where it comes from.
Follow the written proof: it is the argument of the paper wherever the paper is correct. If you find a much shorter proof, still formalize the written one unless it is wrong or not reasonably formalizable, and describe the shorter one (tag SIMPLIFICATION).
Deviations and mistakes of the paper: "Implementation notes" at the end of the module document (tag NOTEBOOK for the paper).

Mechanics
* All agents work in the main folder of the project, each one **only in its own files**. **No git command that writes** (no commit, add, stash, checkout): commits are blocked until the owner sets something up. The coordinator keeps copies.
  Save your progress in your own `.lean` file as soon as a lemma is proved (the file must always compile), because a usage limit may interrupt you.
* Lean only through `scripts/lbuild` from that folder: `scripts/lbuild HormanderBernhardsson.Name` for a module, `scripts/lbuild --file scratch/<you>/X.lean` for one file. It has a memory cap and a lock common to all the agents, so a call may wait.
  Never `lake` directly, never `lake update/clean/cache`, never inside `.lake/packages`. If a Tau Ceti module is not compiled ("read-only file system"), do not get around it: report its name and use something else.
* Keep commands short: work in scratch files that import only what is needed and take less than a minute; prove several independent lemmas per round; do not poll in tight loops; run independent non-Lean commands in parallel.
* Other modules (still `sorry` there) may be used through their statements. Do not edit them, nor `Defs.lean`, `PointEval/`, `lakefile.toml`, `scripts/`.
* Files use the module system (`module`, `public import`, `public section`). An unknown identifier is often a missing `public import`. In files with definitions of the main theorems keep the present first import.
* The linters of the lakefile must be silent: no unused variables, no unused `simp` arguments, lines ≤ 100 characters, no flexible `simp` before a rigid tactic, a docstring for each public declaration.
* `eLpNorm` is `∞` for functions that are not a.e. strongly measurable. Check the type of numerals (`(1/2 : ℝ)`).
* Temporary files only in `scratch/<you>/`. Stop only processes that you started. Do not touch the folders of other projects.
Final report (at most 25 lines): for each declaration proved / not proved and why; problems of the statements; last lines of the build of your module; output of `check_frozen.py`; general lemmas that could go to the common library.
