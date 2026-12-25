# M09 LemmaOne — Lemma 1 and the remark after it

`N = ‖φ‖₁`, `D = Φ - Ψ` (`diffFun φ`), `φ₂(x) = sinc πx`, `I_n` the interval between `t_n` and `λ_n = node n`, `δ_n = λ_n - t_n`, `δ ∈ ℓ²`.

## 1. `exists_tsum_integral_le`
`∫_{I_n} (|f(x)| + |f(-x)|) dx ≤ |δ_n| (|f(x_n)| + |f(-y_n)|)`, with `x_n, y_n ∈ I_n` points of maximum. Since `δ_n → 0`, there is `n_0` with `|δ_n| ≤ 1/4` for `n ≥ n_0`; for these `n` the
points `x_n` are at mutual distance `≥ 1/2`, and the same for the `-y_n`. Plancherel–Pólya (`IsExpTypeLE.tsum_enorm_rpow_comp_le_lintegral`, `p = 2`): `∑_{n≥n_0} |f(x_n)|² ≤ C ‖f‖₂²`. For the finitely many `n < n_0`:
`|f(x)| ≤ C‖f‖₂` on `ℝ` (`PointEval.norm_rpow_ofReal_le_pointConst_mul` with `p = 2`). Cauchy–Schwarz with `δ ∈ ℓ²`. (The paper does not mention that finitely many points may be not separated.)

## 2. `HasForm.exists_conv` (duality)
By M07 (its hypothesis is 1) and 1, `L(f) = ∫ D f` is defined on `PW²`, linear, and `|L(f)| ≤ (2/N)(∫_{-1/2}^{1/2}|f| + C‖f‖₂) ≤ C'‖f‖₂`.
`PW²` with the `L²` norm is a Hilbert space: the closed subspace `TauCeti.paleyWienerBoundarySpace` of `L²(ℝ)`, or `L²(-π,π)` through `TauCeti.paleyWienerFunction` (`AnalysisToolkit.paleyWienerLp_two`,
`mem_paleyWienerLp_two_iff`). `L(g) = ∫ D g` depends only on the class of `g` in `L²(ℝ)`, so it is linear on the subspace; each class has a representative in `PW²`, for which M07 applies. Riesz (`InnerProductSpace.toDual`): there is `h ∈ PW²` with `L(f) = ∫ conj(h) f`. `H(z) := conj(h(conj z)) ∈ PW²` (`conj_conj_mem_paleyWienerLp`), and `H = conj h` on `ℝ`: `L(f) = ∫ H f`.
For real `y`, `f(z) = φ₂(y - z) ∈ PW²` and `H(y) = ∫ H(x) φ₂(y-x) dx = L(φ₂(y-·))` (`PointEval.integral_mul_sinc` for the translated function; `sinc` is even).

## 3. Lemma 1
Left inequality: `φ(0) = 1` and `φ ∈ PW¹`: `PointEval.norm_rpow_le_pointConst_mul`. Right: let `f ∈ PW¹`. Then `f ∈ PW²` (`paleyWienerLp_mono_exponent`),
`f(0) = ∫ φ₂ f` and `∫ Ψ f = 0` (M08), so `f(0) = ∫ Φ f + ∫ (φ₂ - H) f`, because `∫ H f = ∫ D f = ∫ Φ f - ∫ Ψ f`. Hence `|f(0)| ≤ (1/N + ‖φ₂ - H‖_∞) ‖f‖₁`, and `pointConst_le`.
If the norm `‖·‖_∞` were `∞` the inequality is trivial. (This is the computation `f(0) = (F * f)(0)` of the paper, without passing through Schwartz functions: `∫ Hf = ∫ Df` holds for all `f ∈ PW²`.)

## 4. `isExtremal_of_conv_eq`
`H = c φ₂` on `ℝ`. For `f ∈ PW¹`: `∫ Φ f = ∫ D f = ∫ H f = c ∫ φ₂ f = c f(0)`. For `f = φ`: `∫ Φ φ = ∫ |φ|/N = 1` and `φ(0) = 1`, so `c = 1`. Now, if `f ∈ PW¹` and `f(0) = 1`:
`1 = |∫ Φ f| ≤ ‖f‖₁/N`, so `‖φ‖₁ = N ≤ ‖f‖₁`. (Or `PointEval.isExtremal_iff_forall_integral_mul_dualFun` with `p = 1`; the integrand there is `f · Φ`.)

## 5. `conv_eq_of_isExtremal`
`φ ≠ 0` is extremal, so `∫ Φ f = f(0)` for `f ∈ PW¹` (the same theorem). So `∫ (H - φ₂) f = 0` for `f ∈ PW¹`. For `f ∈ PW²` take the approximants `F_n` of `PointEval.exists_schwartz_approx` (`p = 2`): they are
Schwartz on `ℝ`, so they are in `PW¹`, and converge to `f` in `L²`. So `H - φ₂ ∈ PW²` is orthogonal to all of `PW²`; with `f = φ₂(y - ·)` this gives `H(y) - φ₂(y) = 0`.

## Implementation notes
* NOTEBOOK: Plancherel–Pólya needs separated points; the paper does not mention the finitely many `n` with `|t_n - n - 1/2| > 1/4`.
* §4: `∫ Φ φ = 1` needs `φ` real on `ℝ` (`Φ` has no conjugate); proved from the product (`HasForm.exists_ofReal`).
* §3: both inequalities of Lemma 1 come from `PointEval.pointConst_rpow_le_of_dual` at `p = 1`, applied to `f(-·)`, instead of `pointConst_le` directly.
* `HasForm.exists_ofReal` is in `Product.lean` (the sign of `φ` in M07 uses it too). `exists_mem_PW_two_sinc` (`x ↦ sinc π(y - x)` is in `PW²`) is public and also used in M10.
