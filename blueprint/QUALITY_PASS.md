# Quality pass (Tau Ceti filters)

Final pass (25 December 2026) on the finished formalization, with the criteria of `GUIDE_quality.md`, by two agents (one for each group of files) and by the coordinator.

## Mechanical checks on the final code
* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in `HormanderBernhardsson/` (`grep`).
* The axioms of the 32 main theorems, and of all constants of the library, are `propext`, `Classical.choice` and `Quot.sound`.
* `scripts/lbuild HormanderBernhardsson`: no errors, no warnings, with the Mathlib standard linter set.
* `#lint in HormanderBernhardsson` (14 linters): 0 errors in 326 declarations and 290 automatically generated ones.
* 17 files, 7018 lines, at most 100 characters in a line. In the files written for this paper the longest proof has 79 lines (146 before the pass); in `PointEval/` six proofs have between 81 and 99.
* No public statement changed since the reviews (comparison with a copy of the reviewed scaffold).
* `NatBinders.lean`: in the 32 main statements and the 63 statements and definitions examined, only indices, exponents and numbers of steps are natural numbers. `check_binders.py`: 3 integrals to review, all right.

## Q1. Library duplicates
Now taken from the libraries:
* LinearPart, Nonlinear, FixedPoint, Product, LemmaOne: `TauCeti.memℓp_two_iff_summable_sq` (its module was compiled for this) instead of two own lemmas.
* LinearPart: the bounded diagonal operators are `lp.diagonalCLM` of Tau Ceti. Nonlinear: `lp.norm_mono`.
* FixedPoint: the block of 90 lines with the Taylor polynomials of the cosine, copied from MR4802989, is replaced by `cos_le_sum_range_five`, from `Real.hasSum_cos` and `Antitone.alternating_series_le_tendsto` of Mathlib.
* Product: `Complex.norm_cos_le_exp_abs_im`, `Real.summable_one_div_nat_add_pow_iff` (Tau Ceti). Equation: `Real.sinc_pi_mul_intCast` (Tau Ceti). SignFormula: `geom_sum_eq`, `IsLowerSet.eq_univ_or_Iio`. Main: `lp.norm_apply_le_norm`.

Kept after a search:
* `exists_hasMatrix_of_schur`: the Schur test of Tau Ceti (`lintegral_rpow_lintegral_mul_le`) is an inequality of integrals in `ℝ≥0∞`; the operator on `ℓ²` would still have to be built from it. Judged not shorter, not tried.
* `hasSum_half_even`, `hasSum_half_odd`: Mathlib has the `tsum` form over `ℕ+` only.
* `summable_mul_of_abs_le`, `half_le_abs_int_add_half`, `abs_le_of_mem_uIcc`, `abs_integral_le_of_abs_le`, `abs_cos_sub_one_le`: nothing found.
* `sum_inv_sq_le`, `exists_summable_bound`, `norm_le_integral_norm_add_norm_deriv`, `setIntegral_abs_uIoc`, `measurable_sign_cos`, `norm_sign_le` (Mathlib and Tau Ceti have lemmas for `Real.sign`, not for `SignType.sign`), `exists_mem_PW_two_integral_eq`: nothing found.
* `exact?` ended with a timeout for 6 statements of the first group of files and 7 of the second, so for these the search is not a proof of absence.

## Q2. Project duplicates
* `invHalf` (PartialFractions) replaces the two private copies `u`, with one reflection lemma. `hasSum_sq_l2` (LinearPart) replaces two copies.
* Nonlinear: Steps 1 and 2 of Theorem 3 share `qTerm` and `abs_integral_qTerm_sub_le`.
* `HasForm.exists_ofReal`, `node_pos`, `strictMono_node`, `tendsto_node_atTop` (Product), `integrable_of_mem_PW_one` (SquareWave), `exists_mem_PW_two_sinc` (LemmaOne) replace copies in other files; LemmaOne uses `PointEval.integrable_mul_dualFun_of_memLp` and `PointEval.continuous_ofReal_comp`.
* `PointEval`: two copies of the invariance of `PW^p` under `z ↦ -z` are one, `comp_neg_mem_PW`.
* Left: `IsZeroSeq.unique` (Main) and `normPow_comp_neg` (LemmaOne) would be better in `PointEval/`; Nonlinear proves once more that `node` is positive, because it does not import Product.

## Q3. Hypotheses and imports
* Dropped `0 ≤ R` from the Schur lemma and `0 ≤ a n` from `summable_mul_of_abs_le`.
* The unused part of the copy of MR4802989 is removed (75 declarations and one file): every declaration of the library is used by a theorem of `comparator/challenge.json`.
* `abs_cos_mul_prod_le`: three hypotheses that follow from the others are dropped. Two unused imports of Product are removed.
* `ht : Tendsto t atTop atTop` in `HasForm.integral_diffFun_mul` follows from `HasForm φ t`; it is kept, because the statement was fixed after the review and every use has it.

## Q4. Proofs
* `hasSum_matA_column` (121 lines), `proposition1` (106), `norm_apply_nonlin_sub_le` (95) and `step_one` (71) are split into the steps of the documents.
* `HasForm.integral_diffFun_mul` (146 lines) and `norm_zeroProd_le_of_nonneg` (112) are split into the steps of M07 and M06.

## Q5, Q6. Names, docstrings, blueprint
* All module docstrings say what the file proves and how; every public declaration has a docstring. Each `blueprint/Mxx_*.md` ends with "Implementation notes".

## Files copied from MR4802989 (`PointEval/`)
They passed the quality pass of that paper. Here only the imports, the module docstrings and the unused declarations changed.
