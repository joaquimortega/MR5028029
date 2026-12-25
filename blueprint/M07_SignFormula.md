# M07 SignFormula — `∫ (Φ - Ψ) f`

`N = ‖φ‖₁ = normPow 1 φ`; it is positive, since `φ(0) = 1` (`PointEval.normPow_pos`). `λ_n = node n`.

## 1. The sign of `φ`
Let `x` be real, `x ≠ ±t_n` for all `n`. The factors `1 - x²/t_n²` are real, negative for `t_n < |x|` and positive for `t_n > |x|`. As `t_n ↑ ∞`, there is `M` with `t_n < |x| ⟺ n < M`. So
`φ(x) = (∏_{n<M} (1-x²/t_n²)) · P`, with `P` the product over `n ≥ M`: a limit of positive numbers, so real and `≥ 0`. Only almost every `x` matters, and `φ(x) ≠ 0` for almost every `x`
(`PointEval.ae_apply_ne_zero`, module `PointEval.Variation`: add the import), so `P > 0` and `φ(x)` is real with sign `(-1)^M`. No summability of `1/t_n²` is needed. (Tested in `scratch/rv2/Chain.lean`.) Then
`Φ(x) = |φ(x)|^{-1} φ(x)/N = (-1)^M/N`.

## 2. As a series
`(-1)^M = 1 + 2 ∑_n (-1)^{n+1} 1_{|x| > t_n}` (finite sum, telescoping). In the same way, for `|x|` not a half-integer, with `λ_n` in place of `t_n`:
`-sgn cos πx = 1 + 2∑_n (-1)^{n+1} 1_{|x| > λ_n} - 2 · 1_{|x| < 1/2}`: the value is `-1` on `|x| < 1/2`, `1` on `1/2 < |x| < 3/2`, and it changes at each `λ_n`.
So, except on a countable set,
`Φ(x) - Ψ(x) = (2/N) [ 1_{|x| < 1/2} + ∑_n (-1)^{n+1} (1_{|x| > t_n} - 1_{|x| > λ_n}) ]`, a finite sum for each `x`.
Check of the paper: the factor in front must be `‖φ‖₁/2`, and not `1/(2‖φ‖₁)`.

## 3. Integration
`χ_n(s) = 1_{s > t_n} - 1_{s > λ_n}` is `±1` on the interval `I_n` between `t_n` and `λ_n` (`+1` if `t_n < λ_n`) and `0` outside, up to end points. As `t_n, λ_n > 0`,
`∫_ℝ χ_n(|x|) f(x) dx = ∫_{t_n}^{λ_n} (f(x) + f(-x)) dx` (oriented integral), and `∫ |χ_n(|x|) f(x)| dx = ∫_{I_n} (|f(x)| + |f(-x)|) dx`.
By hypothesis these are summable, so `hasSum_integral_of_summable_integral_norm` gives the formula, and `TauCeti.integrable_of_hasSum_of_summable_integral_norm` (`TauCeti.MeasureTheory.Integral.DominatedConvergence`) the integrability. Separate first the term `1_{|x|<1/2} f`. The hypothesis is needed: `Φ - Ψ` need not be in `L¹` nor in `L²`.
The intervals `I_n` may overlap (only `(t_n - λ_n) ∈ ℓ²` is known); the formula with the functions `χ_n` does not see it.

## Implementation notes
- NOTEBOOK: the factor `1/(2‖φ‖₁)` of the paper in front of `∫ (Φ - Ψ) f` must be `‖φ‖₁/2`.
- The sign of `φ` is proved for every real `x`, as `φ x = (-1)^M ‖φ x‖`, with weak inequalities only; `φ x ≠ 0` (a.e.) is used only to cancel the norm in `Φ`.
- `χ_n` is written as `± indicator (uIoc t_n λ_n)`, so there is no case distinction on the order of `t_n` and `λ_n`.
- §§1–2 are one lemma, `HasForm.ae_hasSum_ite_sub_ite`: a.e., `(N/2)(Φ - Ψ) - 1_{|x|<1/2}` is the series of the `(-1)^{n+1} (1_{|x|>t_n} - 1_{|x|>λ_n})`.
  The integral, the norm integral and the integrability of one term are `integral_ite_sub_ite_mul` (§3).
