# Review rv1: Sections 3 and 4 (pp. 81-87)

Files: `Defs`, `PartialFractions`, `LinearPart`, `Nonlinear`, `FixedPoint` (`.lean`), M02-M05.
Tests: `scratch/rv1/num.py` (numerics), `scratch/rv1/T1.lean`, `T5.lean` (elaborated statements and definitions), `scratch/rv1/T2.lean` (proved sanity lemmas, compiles without errors), `scratch/rv1/T3.lean`, `T4.lean` (finding S3).

**Verdict.** No blocking finding. I found no false statement in the five Lean files, and the proofs of M02-M05 are right. Two sentences of the blueprint accuse the paper of errors that it does not make;
they must be corrected before they reach NOTEBOOK.md or `fixed/` (S1, S2). One coercion should be changed before the statements are frozen (S3).

## Findings

### Should fix
**S1. M04 §6: the intermediate bound of the paper (p. 87) is true.** M04 says that
`|β^±| ≤ |ξ_n² - η_n²|/2 + 2|ξ_n³ - η_n³|/(3(1-2ε))` "is false if `ξ_n` and `η_n` have different signs". It is not. Split the integrand as `y cos πy + ((y/T)/(1-y/T)) y cos πy`.
- `y cos πy` is odd, so `|∫_η^ξ y cos πy dy| = |∫_{|η|}^{|ξ|} y cos πy dy| ≤ |ξ² - η²|/2` for any signs (the parts of opposite sign cancel).
- The second part is at most `2y²/(1-2ε)` in absolute value, and `∫` of `y²` between `η` and `ξ` is `|ξ³ - η³|/3` for any signs.
What is false is only the bound by absolute values, `∫|y| ≤ |ξ²-η²|/2`, which the paper does not claim. Numerically: 200000 random cases with both signs, `T = ±1/2, ±3/2, 5/2`, maximal quotient 0.99999999.
*Repair*: delete the sentence. The direct bound `|β^±| ≤ (ε + 2ε²/(1-2ε))|ξ_n - η_n|` of M04 is right and simpler: keep it as the proof, as a simplification and not as a correction. Do not list this as an error of the paper.

**S2. M05 §1: the paper does not state the false inequality.** M05 says "The paper says it for the integrands". The PDF (p. 84) and the TeX (line 261) state the inequality between the two *integrals*, which is true
(checked for `k ≤ 1500`). It is true that the inequality of the integrands fails for `x < 0`; so the paper only omits the reason ("We see that").
*Repair*: "The paper gives no reason; the inequality does not hold for the integrands when `x < 0`, one has to symmetrize first." It is a missing detail, not a mistake.

**S3. `Defs.fixMap` and `FixedPoint.theorem3`: where the coercion goes.** `nonlin (x + B w)` elaborates to `nonlin (⇑x + ⇑(B w))`, a sum of functions, while `isSolution_add_iff` has `⇑(x + B w)`.
The two are equal by `rfl` (T2), so the statements are true and faithful; but the lemmas of `Nonlinear` are about `nonlin ⇑ξ` and do not apply directly: `memℓp_nonlin h : Memℓp (nonlin (x + B w)) 2` and
`rw [fixMap, norm_neg]; exact norm_apply_nonlin_le hB h` both stop with "deterministic timeout at `whnf`" (T3; its errors are the point of the test).
*Repair*, before the statements are frozen: in `fixMap` write `-B (toL2 (nonlin (x + B w : L2Seq)))`, and in the first part of `theorem3` write `Memℓp (nonlin (x + B w : L2Seq)) 2`. With this form both applications compile (T4).
If the present form is kept, the cheapest way round is to give the implicit argument, `memℓp_nonlin (ξ := x + B w) h`, or to start with `rw [← lp.coeFn_add]` (both tested in T4).

### Minor
**m1. Misprint of the paper not recorded, p. 86, Step 2 (also in the TeX, line 310).** `α_n = π⁻¹(sin πξ_n - sin πη_n - (ξ_n - η_n))` must be `π⁻¹(sin πξ_n - sin πη_n) - (ξ_n - η_n)`, as in (10). Harmless. Add to the notebook.

**m2. M03 §1, `C(n,-m)` on p. 83.** The remark is right (the computation gives `C(n,-1-m)`), but the display of the paper is still a true equality, since `C(n,-m) = 0 = C(n,-1-m)` for `n, m ≥ 1`. Say "misprint without consequences".

**m3. M03 §6, diagonal operators.** No lemma is named. `lp.mapCLM` with `norm_mapCLM_le` (`Mathlib/Analysis/Normed/Lp/lpHolder.lean`) gives `D₁`, `D₂`; `lp.hasSum_inner` gives the entries of `A†`.

**m4. M04 §1, Schur test.** Name it: `TauCeti.lintegral_rpow_lintegral_mul_le` (module `TauCeti.MeasureTheory.Integral.SchurTest`) with `p = 2` and counting measures (`∫⁻(∫⁻ k g)² ≤ A·B·∫⁻ g²`). It is in `ℝ≥0∞`, so the direct proof by Cauchy-Schwarz may cost the same.

**m5. M05 §1, numerals.** `0.088 · 12√5/π = 0.751621…`, not `0.751618…`. The bound `I ≤ 0.7516` that is used is not affected.

**m6. M05 §1, "or `Real.cos_le…` in Mathlib".** I found no upper bound of degree 8 there (only `cos_le_one_sub_mul_cos_sq`, `cos_bound` for `|x| ≤ 1`, …). Leave only `cos_sin_taylor`; it is `private` in MR4802989, and so are the declarations it needs: `cosT`, `sinT`, `hasDerivAt_cosT`, `hasDerivAt_sinT`, `hasDerivAt_pow_div_factorial`, `nonneg_of_hasDerivAt_nonneg`. All have to be copied.

**m7. M04 §5, `dif_pos`** is deprecated in this Mathlib (`dite_eq_left`); also `Set.mem_setOf_eq` (`Set.mem_ofPred_eq`). They give linter warnings.

**m8. README, "Not formalized".** The intermediate displays of pp. 84-86 are not separate statements: `w_n ≤ w_1/n²`, `‖w‖ ≤ √ζ(4) w_1`, `‖Bw‖ ≤ π/(12√5)·I`, (11), (12). They are steps of proofs, so this is acceptable; one line in the README would say it.

## The paper: gaps and misprints in this part
- p. 83: `C(n,-m)` for `C(n,-1-m)` (m2). The interchange of the sums in `‖Ax‖² + 2⟨x,v⟩² = π²‖x‖²` is not justified; M03 §2 does it.
- pp. 83-84: "BA = I" and "AB = I" are interchanged. Confirmed: the rows `∑_n a_{k₁,n} a_{k₂,n}(1-(2n+1)⁻²)` give `AB = I`.
- p. 84, Lemma 4: no reason for the inequality of the integrals (S2). p. 86: misplaced parenthesis in `α_n` (m1).
- p. 86, (13): one constant `C` for the sums over `n` and over `k`, without a comment (as M04 says). It is right.
- p. 87: the bound of `β^±` is right (S1).
- Seen in passing, outside my part (p. 79): `g` must be `χ_{(-1,1)} Ψ`, not `χ_{(-π,π)} Ψ`, since `Ψ` has period 2; with `(-π,π)` neither the formula for `Ψ̂` nor `ĝ(0) = 0` holds.

## Checked and found right
**Statements in Lean** (T1 and T5 print the definitions and 13 of the statements with all types; T2 proves the items marked *).
- Indices: `node n = N + 1/2` *, `matA k n = 1/(N+K+1/2) + 1/(N-K+1/2)` *, `matB n k = b_{N,K}` *, `matD k n = d_{N,K}` *, with `N = n+1`, `K = k+1`. The order row/column in `HasMatrix` fits `(Ax)_k` and `(By)_n`.
- Casts: `![a, b, b] i : ℤ` is cast to `ℝ` after the evaluation; the products over `Fin 2, 3, 4` are `u_a²`, `u_a u_b²`, `u_a² u_b²` *. All divisions, `1/2` and the decimals are real; `0.042 = 42/1000` *; the exponents are natural numbers.
- Junk values: the denominators `n + a + 1/2`, `node n ± K` are never 0; `1 - (2K)⁻² ≥ 3/4`; the integrand of `rhs` is continuous on `[-1/2, 1/2]`; for `‖ξ‖ < 1/2` the integrands of `nonlin` are continuous.
  `toL2` is the sequence itself where it is used, by `memℓp_nonlin` *; `theorem3` states it. `norm_eq_of_tsum_eq_zero`: the series always converges for `x ∈ ℓ²`.
- `IsSolution` contains the convergence of the series. `HasMatrix.unique` makes the statements "for every `B` with `HasMatrix B matB`" refer to one operator, and `proposition1` gives its existence.
- `halfSum a` for `r ≤ 1` is not used.
- Equations (8) and (9), compared with the page images of pp. 81-82: `IsSolution` is (8), `rhs` is `w_k` with the factor `1/π`, `nonlin` is `Q`. I also derived (8) from (7) by hand, signs included.
- The definitions of Section 2 in `Defs.lean`, compared with pp. 78-79: `squareFun` is `Ψ = -‖φ‖₁⁻¹ sgn cos πx` (the minus sign is outside the cast of the sign, and the quotient is real), `diffFun` is `Φ - Ψ`,
  `dualFun 1 φ` is `φ/(|φ| ‖φ‖₁)` (value 0 at the zeros of `φ`), `zeroProd` and `HasForm` are (5). The sign is consistent: `φ > 0` on `(-t₁, t₁)`, `t₁ ≈ 1.44`, and `-sgn cos πx = 1` for `1/2 < |x| < 3/2`.

**Proofs.** I followed all the steps of M02-M05 and rederived the formulas of M02 Steps 1-5; M03 §§1-6 (the vectors `e_n` are orthonormal, `π² - 2(π²/2-4) = 8`, both computations of Proposition 1); M04 §§1-6 (the algebra of §2 is proved in T2 *, `(2√2)⁻¹(1/2+π²) = (3/√2)(ζ(2)+1/12)` *); M05 §§1, 2, 4.
The interface of M03 §2 works: `Orthonormal.orthogonalFamily.linearIsometry` with `E = WithLp 2 (L2Seq × ℝ)` compiles and gives `HasSum (x n • v n) (V x)` *.

**Library names.** They exist and fit: `hasSum_riesz_weight`, `HasSum.of_nat_of_neg_add_one`, `HasSum.of_nat_of_neg` (converse `HasSum.nat_add_neg`), `Summable.hasSum_iff_tendsto_nat`, `Finset.sum_range_sub`, `OrthogonalFamily.hasSum_linearIsometry`,
`lp.ext_continuousLinearMap`, `lp.norm_apply_le_norm`, `Real.one_sub_sq_div_two_le_cos`, `hasSum_zeta_four`, `ContractingWith.exists_fixedPoint'`, `Real.pi_gt_d4`, `Real.pi_lt_d4`.

**Numerics.**

| Quantity | Value | Bound |
|---|---|---|
| Lemma 3: `C(a,b,b)`, `C(a,a,b,b)`, three pairs | agree to 1e-11 | |
| Lemma 3: `C(1,4)`, `C(3,3)`, distinct `a_i` | agree up to the tail of the truncation (1e-4 for `r = 2`) | |
| `∑ 1/(n+1/2)²` | 0.9348020 | `π²/2 - 4 = 0.9348022` |
| columns, weighted columns / rows (entries (1,1),(1,2),(3,3),(4,6)) | error 1e-14 / 1e-5 (the tail) | |
| singular values of `A`, 12000 × 300 | from 2.82960 to 3.141593 | `2√2 = 2.82843`, `π` |
| `‖B‖`, 1500 × 1500 | 0.353514 | `(2√2)⁻¹ = 0.353553` |
| `‖D‖`, 1500 × 1500 | 9.86644 | `1/2 + π² = 10.3696` |
| `I` | 0.746476 | `0.75162` needed |
| `‖Bw‖`; bound of the proof | 0.08660; 0.087398 | 0.088 |
| Step 1 at `ε = 0.13` | 0.0418498 | 0.042 |
| Step 2 at `ε = 0.13` | 0.727462 | 0.73 |
| fixed point `‖x‖`; `‖δ‖` | 0.004446; 0.083272 | 0.042; 0.13 |
| `τ_1, …, τ_4` | 1.44179, 2.46577, 3.47568, 4.48113 | |

- A *square* truncation of `A` has singular values below `2√2` (1.29 for 1500 × 1500). It is an effect of the truncation: rows are missing. With 12000 rows for 300 columns the bound holds.
- The rational bounds of M05 §2 (`π² ≤ 9.8697`, `1/√2 ≤ 0.70711`) are enough: 0.0418504 and 0.7274715; both final inequalities are proved in T2 with `norm_num` *.
- M05 §1: the polynomial bound with `3.1415 < π < 3.1416` gives `I ≤ 0.746629` (exact rational arithmetic). Degree 4 gives 0.75195: not enough, as M05 says. `(1+u)/(1-u)² ≤ 1+3u+5u²+7u³+13u⁴` on `[0,1/4]`: the exact coefficient is `(9-7u)/(1-u)² ≤ 12.89`.
- Random finite sequences, `ε ∈ {0.05, 0.13, 0.3, 0.45}`: the quotients to the bounds of Steps 1 and 2 are at most 0.50 and 0.21. The residual of (8) at the computed `δ` is 1.1e-4 for `k ≤ 50` (truncation at 1500).

## Not checked
- The theorems and proofs of Sections 1 and 2, and M06-M11 (rv2). From Section 2 I checked only the definitions in `Defs.lean` and the passage from (7) to (8). I read `Equation`, `Main`, `Product` only for the interfaces.
- No theorem of the five files is proved here; the evidence is the computation by hand, the numerics and the sanity lemmas.
- I compared the TeX with the PDF only in some displays of Section 4. I did not check the proofs of the library, nor "after 15 iterations".
