# Final review of MR5028029

Reviewer: independent agent (Claude Opus 5.6), 2026-12-25. Sources read: the PDF of the book (all 12 page images), the TeX, `HormanderBernhardssonChallenge.lean`, README, formalization.yaml, NOTEBOOK, `fixed/`. `reviews/rv1`, `rv2` were read after my own checks and before this file was written; `STATE.md` (which has a short list of findings and numerical values) and `blueprint/README.md`, `blueprint/M06` were read earlier.

## Verdict

**Accept after small corrections. No blocking finding.** All the numbered results of the paper (Theorems 1-3, Lemmas 1-4, Proposition 1) are there, and each of the 26 statements says what the paper says, with the right indices and constants; I found none false or vacuous.
All the accusations of section A of the notebook are right, with the right page. The added proof in the corrected paper holds. The findings are one false sentence in the metadata, one misprint of the paper that was missed, one page of the red PDF that is cut, and wording.

## Blocking

None.

## Should fix

**S1. `formalization.yaml`, `description`: "Theorem 2 (the equation for the zeros has a solution, which is unique)" is false as written.** The solution is unique among those with `‖δ‖ ≤ 0.13` (`existsUnique_isSolution`), not in `ℓ²`.
The equation (7) depends on `t_n` only through `∑ (-1)^n ∫_{t_n}^{n+1/2}`, so `t_1` and `t_3` (same sign) can be interchanged: `δ' = (3/2 - τ_3, δ_2, 7/2 - τ_1, δ_4, …)` is another solution in `ℓ²`, with norm about 2.85 (`scratch/rvf/swap.py`: the two residuals are equal to 12 digits; (7) ⟺ (8) for every `δ` is `isSolution_iff_hasSum_sinc`).
README, row of Theorem 2, "it is the only one", can be read in the same wrong way.
*Proposed:* yaml: "Theorem 2 (the equation for the zeros has a solution with ℓ² norm at most 0.13, and only one)"; README: "(8) has a solution with `‖δ‖ ≤ 0.13`, and only one with this bound".

**S2. A misprint of the paper is missing in NOTEBOOK section A and in `fixed/`: p. 83, proof of Lemma 2.** "we apply the Cauchy–Schwarz inequality to the second term on the **right-hand side**": the term `2(∑ x_n/(n+1/2))²` is on the **left-hand side** of the identity `‖Ax‖² + 2(…)² = π²‖x‖²`; the right-hand side has only one term. The corrected paper (p. 5) still has it.
*Proposed:* entry A.8, "P. 83, proof of Lemma 2. 'the second term on the right-hand side' must be 'on the left-hand side'", and
`c(83, "A.8", "The term is on the left-hand side.", r"to the second term on the [[-right-]][[+left+]]-hand side and use that")`. ("right-hand side" occurs also on p. 80, so the longer context is needed.)

**S3. `fixed/hormander_bernhardsson_fixed_red.pdf`, p. 3: the first display of the proof of Lemma 1 runs off the page** (overfull by 80 pt: the last "dx." is cut by the edge of the paper); the second one goes 47 pt into the margin. The clean PDF is right.
*Proposed:* give these two corrections a red version (fifth argument of `c`) without the deleted fraction, as was done for "Thm. 36". The matched pieces must then start in the text before the display. First one: start the piece at `We begin by noting that \[ …`, with the red version
`We begin by noting that {\color{red}(printed with the factor $\frac{1}{2\|\varphi\|_{1}}$)} \[ {\color{red}\frac{\|\varphi\|_{1}}{2}}\, ((\Phi-\Psi)\ast \varphi_2)(y)=`; second one: the same, from `By duality, we therefore find that \[ …`.

**S4. Four of the 26 statements are not in the table of README nor in `main_results` of formalization.yaml**: `PointEval.exists_isExtremal`, `PointEval.IsExtremal.not_isExpTypeLE`, `PointEval.pointConst_two`, `PointEval.isExtremal_two_iff`. They are statements of p. 78 of the paper.
Also `pointConst_eq` is for `0 < p < ∞`, while the README row says `1 ≤ p < ∞`.
*Proposed row:* "p. 78: (3) has solutions for `0 < p < ∞`, of type exactly `π`; `φ₂ = sinc πx`, `𝒞₂ = 1` | `PointEval.exists_isExtremal`, `PointEval.IsExtremal.not_isExpTypeLE`, `PointEval.isExtremal_two_iff`, `PointEval.pointConst_two`", and the four entries in the yaml.

**S5. Claims that are not true yet (work in progress).** `@STATUS@` (README), `@SIZE@`, `@WALL@` (yaml) are not filled. The yaml says "The main statements are checked by lake comparator", and `comparator/README.md` lists `last_run.log`: there is no such file. Run it after the quality pass, or remove the sentence.

## Minor

1. **Convergence of the series in `lemma3` and `theorem3`.** `halfSum` and `nonlin` are `tsum`s, which are `0` when the series diverges, and the statements do not say that they converge (`IsSolution`, `HasMatrix`, `HasForm`, Theorem 1 do; in `norm_eq_of_tsum_eq_zero` the bare `∑'` is harmless, by Cauchy–Schwarz; `zeros_of_iteration` uses `nonlin` through `fixMap`). Both statements are true and the series do converge; but from the self-contained file alone a reader cannot exclude the junk value, e.g. in `halfSum a = 0`.
   The library has the strong forms (`hasSum_halfSum_of_injective`, `…_two`, `…_three`, `…_four`, `hasSum_nonlin`, `memℓp_nonlin`). *Proposed:* add these `HasSum` theorems to `comparator/challenge.json`, or say in the docstrings that convergence is proved there. The sentence of `blueprint/README.md`, "Series are stated with `HasSum`, so convergence is part of each statement", is not true for these.
2. **`lemma4`, `theorem3`, `zeros_of_iteration` take `w : L2Seq` with `w k = rhs k`.** That such a `w` exists is `memℓp_rhs`, not one of the 26. The hypothesis can be satisfied: proved again in `scratch/rvf/T.lean` from the definitions only. *Proposed:* add `memℓp_rhs` to the challenge, or mention it in the docstring of `theorem3`.
3. **Docstrings of `PointEval`** use the numbers of [1] ("(1.1)", "(1.6)", "(3.4)", "Lemma 3.5", "the paper"), and in the self-contained file nothing says so. *Proposed:* in the module docstrings, "The numbers are those of Brevig–Chirre–Ortega-Cerdà–Seip (MR4802989); (1.6) there is (3) here, (3.5) is (4)."
4. **README, "Misprints: … and two more"**: three are listed (A.2, A.3, A.5), so there are three more (A.4, A.6, A.7), four with S2.
5. **NOTEBOOK B.9, "The norm … is about `0.0832`"**: that is the value of a truncation. For sizes 200, 400, 800, 1600 I get 0.08309, 0.08319, 0.08325, 0.08328, with differences that halve: the limit is about `0.0833`. The four zeros are right (1.441789, 2.465770, 3.475680, 4.481126).
6. **Added proof, p. 81 (`corrections.py`, A.1).** Two details: (a) "let `m` be such that `|x-m-1/2| ≤ 1/2`": for `x = 1` also `m = 0` satisfies it, and there is no factor with index 0; write "let `m ≥ 1` be an integer such that". (b) (5) asks for `0 < t_1 < t_2 < ⋯`; add "Then `0<t_1<t_2<\cdots`" after "for all `n`, which holds if `‖δ‖ ≤ 0.13`".
7. **B.10 is not in the corrected paper.** The sentence "whence `φ₂-(Φ-Ψ)*φ₂=0`, and consequently `c=1`" is unchanged. *Proposed:* "whence `c=1`, and consequently `φ₂-(Φ-Ψ)*φ₂=0`" (the integral is `c φ(0)`). It is a question of order, not an error: B is the right place.
8. **The corrected paper has the abstract of arXiv**, which is not in the PDF of the book, and the addresses and e-mails of arXiv: those of Bondarenko and Radchenko are different in the book (p. 77). `make_base.py` says that `base.tex` is "the text printed in the book". *Proposed:* put the addresses of the book, and say in `make_base.py` that the abstract is the one of arXiv.
9. `fixed/make_fixed.py`, docstring: the name `paley_wiener_point_evaluation_fixed_red.tex` is from another project.
10. README, row `zeroProd_mem_PW`: add the hypotheses "`δ ∈ ℓ²`, `|δ_n| ≤ 1/4`".
11. **P. 78, last sentence of Section 1, "our operator equation has a unique solution".** By the example of S1 the uniqueness holds only in a ball; p. 84 says it rightly ("a unique solution … in the ball"). The notebook has no entry. *Proposed:* a clarification in section B (not a correction): "P. 78. The solution is unique in the ball `‖δ‖ ≤ 0.13`, not in `ℓ²`: the numbers `t_1` and `t_3` can be interchanged." No change of the paper is necessary.

## What I checked

**Definitions.** `IsExpTypeLE`, `paleyWienerLp` (type `≤ t`, entire, `L^p` on `ℝ`; exponent `ENNReal.ofReal p`, right for `p > 0`), `PW`, `normPow` (`‖f‖_p^p`), `pointConst` (the infimum is of a nonempty set bounded below, and `pointConst_eq` gives its value), `IsExtremal` (= (3) with a minimum), `dualFun` (value 0 at the zeros of `φ`, a null set), `IsZeroSeq`,
`node`, `coeff`, `matA`, `matB` (row `n`, column `k`; no zero denominators; entries (1,1), (2,1), (1,2) tested in Lean), `HasMatrix` (determines the operator: tested in Lean), `rhs` = `w_k`, `IsSolution` = (8) with convergence, `nonlin` = `Q`, `toL2` (not junk on `K`, by the first part of `theorem3`), `fixMap`, `ballK`, `squareFun`, `diffFun`, `zeroProd`, `HasForm` = (5).
There is no subtraction or division in `ℕ`; the casts are right.

**The 26 statements**, one by one against the page images: indices (`n+1`, `k+1`), signs (`(-1)^(n+1)` in (7), `(-1)^(k+2)` in the integration by parts), constants (`2√2`, `π`, `0.042`, `0.73`, `0.088`, `0.13`).
The hypotheses that are more than in the paper are only `a ≠ b` in Lemma 3 (implicit there) and `φ ∈ PW¹` in Lemma 1 (stated before (5)). In `lemma1` the bound is in `ℝ≥0∞`, and `H ∈ PW²` is bounded, so it is not trivial. In `zeroProd_mem_PW` the junk value `1` of a divergent product is not in `PW¹`. The hypotheses of the conditional statements can be satisfied together (`scratch/rvf/T.lean`: `w` from the definitions; `B`, `φ`, `τ` from `proposition1` and `theorem1` of the challenge file, whose proofs are `sorry` there).

**The proofs of the paper**, the displays of pp. 79-87, by hand: (7) ⟹ (8), both computations of Proposition 1 (rederived, with the final values `π²(1-(2k)⁻²)` and `π²/(1-(2n+1)⁻²)`), Lemma 2 (`π² - 2(π²/2-4) = 8`), Lemma 3, the estimates of Lemma 4 and of Steps 1 and 2 (their constants also numerically: 0.0874, 0.04185, 0.7275).

**NOTEBOOK.** A.1-A.7: each accusation, page and repair is right (A.1 really is a gap: `φ ∈ PW¹` is assumed before (5) and never proved; for `δ_n = 1/2` the product is `sinc πx`, not in `L¹`; A.7 compared with the PDF of [1]). B.1-B.11, C.1-C.5, D: right, except the number in B.9 (minor 5).

**Corrected paper.** The 16 changes against section A (all of A.1-A.7 are there) and against the pages of the red PDF; pp. 3 and 4 of the clean one. The added proof, line by line: `t_n ≥ n`; `∏(1+|z|²/n²) ≤ e^{π|z|}`; the product of the cosine without its first factor; the quotient of the factors; `(n+1/2)/t_n = 1 + δ_n/t_n`; `|t_n²-x²|/|(n+1/2)²-x²| ≤ 1 + 4|δ_n|/|n-m|` for `x ≥ 1` (so 6 is enough);
Cauchy–Schwarz with `∑ n⁻²` and `∑_{n≠m}(n-m)⁻²`; the `m`th factor, where `|x-m-1/2|` cancels and `4x²-1 ≥ (3/2)(1+x²)`; `φ` is even and continuous, which gives `|x| ≤ 1`. It is correct; at `x = m+1/2` the quotient is understood as a limit.

**Numbers.** The first four zeros and the norm, with truncations up to 1600 (`scratch/rvf/num.py`). The arXiv number and title.

## What I did not check

- The Lean proofs, `sorry`, axioms, builds, the comparator: two agents were editing the files. Only: the text search finds no `sorry` in `HormanderBernhardsson/`, `scratch/check_frozen.py` reports 0 changed statements (it does not cover `PointEval/`), and the text of the 26 statements of the challenge file, `PointEval/` included, is the one of the present sources (`scratch/rvf/cmp.py`).
- The bounds (1), "after 15 iterations", the quotations from [3], and the statements quoted from [1] other than Theorem 3.6 and Lemma 3.5.
- The text of the clean PDF outside pp. 3-4 (I read the red one), and the parts of formalization.yaml about cost, models and process.
