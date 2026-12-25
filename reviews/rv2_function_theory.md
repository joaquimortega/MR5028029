# Review rv2: Sections 1 and 2 (pp. 77–81), modules M06–M11

Read: the PDF pp. 77–81 (formulas on the page images of pp. 79–81), the TeX of Section 2, `Defs`, `PointEval/Defs`, `Product`, `SignFormula`, `SquareWave`, `LemmaOne`, `Equation`, `Main`, M06–M11, README.
Lean and Python tests in `scratch/rv2/`.

**Verdict.** No blocking finding. I found no false statement and no hidden hypothesis. The argument of M06 is correct and its constants are uniform. Four repairs are worth making before the implementers start; none changes an existing statement.

## Findings

### Blocking
None.

### Should fix
1. **M07 §3, integrability.** `hasSum_integral_of_summable_integral_norm` gives only the `HasSum` of the integrals and says nothing about integrability, but the first half of `HasForm.integral_diffFun_mul` is `Integrable (diffFun φ x * f x)`.
   Repair: name also `TauCeti.integrable_of_hasSum_of_summable_integral_norm` (`TauCeti.MeasureTheory.Integral.DominatedConvergence`, compiled in the store; `#check`ed). Its hypothesis is the a.e. pointwise `HasSum`, which §2 gives (finite sums).
   Say also that the term `1_{|x|<1/2} f` is separated first (or is the term of index `none` of `Option ℕ`).
2. **M07 §1, the step `φ(x) ≠ 0`.** The route (HasProd at `z = i` ⇒ `∑ 1/t_n² < ∞` ⇒ tail product not zero) is right, but I found no library lemma for "bounded `∏(1+a_n)` ⇒ `∑ a_n < ∞`" by `grep`.
   Shorter: only almost every `x` matters, and `PointEval.ae_apply_ne_zero` (vendored, `PointEval/Variation.lean`) with `hφ.1` and `apply_zero` gives `φ(x) ≠ 0` a.e.
   The partial products over `n ≥ M` are positive, so the limit is real and `≥ 0`; with `φ(x) ≠ 0` the sign is `(-1)^M`. No summability is needed. (Tested: `scratch/rv2/Chain.lean`.) `SignFormula.lean` must then import `PointEval.Variation`.
3. **`Equation.lean`, `HasForm.isSolution_iff`: the docstring says "(7) and (8) are equivalent", but (7) is not in the statement.** The right side is `((Φ-Ψ)*φ₂)(k) = 0`; the paper's (7) is the explicit equation with the integrals of `sinc`.
   The two are linked by `integral_diffFun_mul`, so nothing is lost mathematically. Repair: either add a statement of (7) itself, for instance
   `HasSum (fun n ↦ (-1)^(n+1) * ∫ x in t n..node n, (sinc (π (x-(k+1))) + sinc (π (x+(k+1))))) (-∫ x in -(1/2)..1/2, sinc (π (x-(k+1))))`, equivalent to both, or correct the docstring and list (7) in the README.
4. **README, the list of differences from the paper is incomplete.** The errata below (p. 79 interval, p. 80 factor, p. 80 separation) are only in the module documents; the duality identity of p. 80 (norm = supremum) is not a statement and is not listed.
   And "Not formalized: `𝒞₂ = 1`" is not accurate: `PointEval.pointConst_two` is in the vendored files and proved.

### Minor
5. **M06 §3, reduction to finite products.** "It is enough to bound `|ψ(x)| ∏_{n<N}|q_n(x)|`" uses `ψ(x) ≠ 0`, that is `cos πx ≠ 0`, true because `x ≥ 0` is not a half-integer. Write it:
   `∏_{n<N}(1-x²/t_n²) = ψ_N(x) ∏_{n<N} q_n(x)`, with `ψ_N(x)/ψ(x) → 1`.
6. **M06 §3, name.** `tendsto_prod_cos` is in `GapsAux.lean` of MR4802989, which is not vendored. Use only `Complex.hasProd_euler_cos_prod` (module `TauCeti.Analysis.SpecialFunctions.Trigonometric.EulerCosineProd`, compiled; the namespace is `Complex`, not `TauCeti`).
   For M06 §2 the name is `Summable.hasProdLocallyUniformlyOn_nat_one_add`, on an open ball of radius `R`, then `TendstoLocallyUniformlyOn.differentiableOn`.
7. **M08 §2, name.** `Real.fourier_continuous…` does not exist. This works: `VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hf` (tested in `scratch/rv2/Names.lean`).
8. **M11 §1, name.** `StrictMono.range_inj` is deprecated (warning): use `StrictMono.range_inj_of_wellFoundedLT`.
   M11 §2: I found no `lp.norm_sq_eq…` in Mathlib's `Lp` files; `lp.norm_eq_tsum_rpow` and `lp.norm_rpow_eq_tsum` exist and are enough.
9. **`integral_diffFun_mul`, hypothesis `ht : Tendsto t atTop atTop`** follows from `HasForm` (`HasProd` at `z = i` forces `∑ 1/t_n² < ∞`). Harmless: every use has it from `tendsto_atTop_of_memℓp`.
10. **M09 §2.** Say how `L` is defined on the Hilbert space: `L(g) = ∫ D g` depends only on the class of `g` in `L²(ℝ)`, so linearity on `paleyWienerBoundarySpace` is immediate; each class has a representative in `PW²`, for which M07 applies.
11. **Two free corollaries that the paper states in words.** (i) Theorem 1 ⇒ Theorem 2 (p. 81 "equivalent"): one line from `isExtremal_iff_isSolution` (proved from the scaffold in `Chain.lean`, `rv2_converse`).
    (ii) (8) has only one solution with `‖δ‖ ≤ 0.13` (p. 78 "a unique solution"): immediate from `node_sub_eq_of_isSolution` and the existence of `φ₁`. Optional.
12. **`zeros_of_iteration`, docstring.** The paper speaks only of "a fixed point iteration" (p. 78, "after 15 iterations"): it gives neither the starting point `x_0 = 0` nor an error bound. Both are consequences of Theorem 3 added here; the docstring ("The algorithm of the paper: the iterates `x_0 = 0` …") should say so.

## The paper
- **p. 80, two displays: wrong factor.** `((Φ-Ψ)*φ₂)(y)/(2‖φ‖₁)` must be `(‖φ‖₁/2)·((Φ-Ψ)*φ₂)(y)`, and the same in the duality display (PDF and TeX). M07 has the right constant. No effect later: only finiteness and (7) `= 0` are used.
- **p. 79: `ĝ` is the transform of `χ_{(-1,1)}Ψ`**, not of `χ_{(-π,π)}Ψ` (the period is 2). With the printed interval `ĝ(0) = 0` is false: `‖φ‖₁ ĝ(0) = 0.2832`. The factor `π` in the formula is right.
- **p. 81, gap: `φ ∈ PW¹` for the product built from a solution of (8) is not proved.** Lemma 1 is for `φ ∈ PW¹` ("let `φ` be a function in `PW¹` of the form (5)", p. 79). M06 fills it.
- p. 80: Plancherel–Pólya needs separated points; finitely many `x_n` may not be separated (M09 §1 treats it).
- p. 81: "whence `φ₂-(Φ-Ψ)*φ₂ = 0`, and consequently `c = 1`" is in the wrong order: the integral gives `c φ(0) = φ(0)`, so `c = 1`, and then the difference is 0.
- p. 79: "[1, Thm. 36]" is Theorem 3.6; the "if and only if" with (4) is for `1 ≤ p < ∞`, which is not said there.

## Checked and found right
**M06, line by line.** §1 `t_n ≥ n+5/4`, gaps `≥ 1/2`. §2 `t_n ≥ n+1`, `sinh s ≤ s e^s`, type `π`. §3:
(a) `λ_n/t_n = 1+δ_n/t_n`; (b) `|t_n²-λ_n²| = |δ_n||2λ_n-δ_n|`, and `(2λ_n+1/4)/(λ_n+x) ≤ 2+1/6 ≤ 3`; (c) `|n-m|-1/2 ≥ |n-m|/2`, Cauchy–Schwarz constant `6‖δ‖(2ζ(2))^{1/2}`, and `n+1/2 ≥ (n+1)/2` for `x < 1`;
(d) `|cos πx| ≤ π|x-λ_m|` cancels the only small denominator, `|t_m-x| ≤ 3/4`, `(t_m+x)/(λ_m+x) ≤ 2`, `4x²-1 ≥ (3/2)(1+x²) ⟺ x ≥ 1`, and `π/(2(1+2x)) ≤ π/2 ≤ π/(1+x²)` for `x < 1`.
The exceptional index: for `x ≥ 1` some `λ_m`, `m ≥ 0`, is at distance `≤ 1/2`; at a tie either index works; the case `N ≤ m` is treated; the factor `λ_m²/t_m²` is in (a). The final constant depends only on `‖δ‖`, not on `x`, `m`, `N`.
The excluded points are a discrete set and `φ` is continuous, so the bound extends.
Numerically (`m06.py`): 20 sequences (blocks of `±1/4`, alternating, random, adversarial `±1/(4(n-m))`), about 600 points, also at distance `10⁻⁶` from the half-integers, 4000 factors: no inequality of (a)–(d) fails, and the final quotient is at most 0.32 of the bound.

**M07, sign and constant.** By hand, and numerically (`t.py`) with `t = (0.45, 1.1, 5.2, 5.35, 5.5, 6.5, …)`, that is `δ = (1.05, 1.4, -1.7, -0.85, 0, …)`, with overlapping intervals and both signs: the two sides agree to about 20 digits for two test functions that are not even.

**M08.** Period, shift `m-1/2`, end points `±1/2` by continuity, Poisson, junk value `N = 0`. For a shifted `sinc²(x/2)` (type exactly `π`) `∑(-1)^n f(x+n)` and `∫ f sgn cos πx` are 0 within the truncation error (`10⁻⁶`).

**M09.** Duality, left and right inequality, `c = 1`, the density argument in §5 (the approximants are Schwartz on `ℝ` and of type `≤ π`, so in `PW¹`). `PointEval` lemmas named there exist and fit.

**M10.** Integration by parts and its sign for `k = 1..7`; `(‖φ‖₁/2)H(k) = ((-1)^k/π)(S_k - w_k)` for the same far sequence, `k = 1..7`, to 12 digits, with the denominators of (8) vanishing inside `(0, δ_n)` for some `n, k` (removable: `cos πy = 0` there). Evenness of `H`; lattice uniqueness.

**The chain, as a whole** (`lem1.py`, 400 unknowns). Solving (8) gives `‖δ‖ = 0.0837` (the last unknowns have a truncation error), zeros 1.44179, 2.46577, 3.47568, 4.48112, `1/‖φ‖₁ = 0.540926` against (1) `0.540929`, and `sup |φ₂-(Φ-Ψ)*φ₂| = 5·10⁻⁶`:
this confirms the constant `‖φ‖₁/2` independently. (6) holds for three other sequences.

**Main.** `theorem1` says what Theorem 1 says: `IsExtremal 1` is (3) for `p = 1`, `τ n - (n+1) - 1/2` is `τ_{n+1} - (n+1) - 1/2` of the paper, the bound is with summability, and it adds existence, uniqueness, form (5) and simple zeros. `theorem1_forall` is for every extremal function and enumeration.
**No circularity**: Theorem 2 does not mention `φ`; M06 needs only `δ ∈ ℓ²`, `|δ_n| ≤ 1/4`; `ℓ²` is never assumed for `φ₁`; it comes from uniqueness (vendored, proved). `HasForm.isExtremal_iff_isSolution` assumes `φ ∈ PW¹` and `ℓ²`, and both are supplied by M06 and Theorem 2.
In Lean I derived `node_sub_eq_of_isSolution` from the scaffold statements (`scratch/rv2/Chain.lean`; it rests on their `sorry`, so it tests the interfaces and is not a verified theorem), and the step (⇐) of M10 §4 given evenness and the lattice lemma: the interfaces fit.
`zeros_of_iteration`: the map `G x = -B Q(x+Bw)`, the ball and the rate `0.73` are those of Section 4 (compared with the PDF and the TeX). The error is right: `‖x_m - x*‖ ≤ 0.73^m ‖0 - x*‖ ≤ 0.042·0.73^m`. Not vacuous if Proposition 1 gives `B`.

## Not checked
- Sections 3 and 4, M02–M05 (other referee): `theorem2`, `norm_iterate_sub_le`, `isSolution_add_iff` were used as black boxes. The value 0.13 was seen only through the numerical solution.
- The proofs in `PointEval/` (only that there is no `sorry`/`axiom` in the text), and the statements quoted from [1] and [3] against those papers.
- M08 and M09 were checked on paper and numerically, not in Lean; the size of the Riesz step (M09 §2) for an implementer was not estimated.
- The comparator set-up and `fixed/`.
