# M05 FixedPoint — Lemma 4, Theorem 3, Theorem 2

## 1. `w ∈ ℓ²` and Lemma 4
`w_k = π⁻¹ ∫_{-1/2}^{1/2} cos πx/(x-k)² dx ≥ 0`. The change `x ↦ -x` gives `w_k = (2π)⁻¹ ∫ cos πx [ (k-x)⁻² + (k+x)⁻² ] dx`, and with `u = x/k`,
`k² [ (k-x)⁻² + (k+x)⁻² ] = 2(1+u²)/(1-u²)²`, which increases with `|u|`; `|u| ≤ |x|`. So `w_k ≤ w_1/k²`.
(The paper gives no reason. The inequality is false for the integrands without the symmetrization: `(x-k)⁻² ≤ k⁻²(1-x)⁻²` fails for `x < 0`.)
Hence `w ∈ ℓ²`, `‖w‖ ≤ √ζ(4) w_1`, `ζ(4) = π⁴/90` (`hasSum_zeta_four`), and `‖Bw‖ ≤ (2√2)⁻¹ ‖w‖ ≤ π/(12√5) · I`, `I = ∫_{-1/2}^{1/2} cos πx/(1-x)² dx`.

**Numerics.** Needed: `I ≤ 0.7516` (`0.088 · 12√5/π = 0.751621…`); the value is `0.746476`.
`I = 2∫_0^{1/2} cos πx · (1+x²)/(1-x²)² dx`. On `[0,1/2]`: `(1+u)/(1-u)² ≤ 1 + 3u + 5u² + 7u³ + 13u⁴`, `u = x² ≤ 1/4`, and `cos θ ≤ 1 - θ²/2 + θ⁴/24 - θ⁶/720 + θ⁸/40320`
(the bound of degree 4 is not enough). The integral of the product of the polynomials is a polynomial in `π²` with rational coefficients; use `3.1415 < π < 3.1416` (`Real.pi_gt_d4`, …).
The bound of degree 8 of the cosine is an alternating series bound (see the implementation notes).

## 2. Theorem 3
`x, y ∈ K`, `ξ = x + Bw`, `η = y + Bw`: `‖ξ‖, ‖η‖ ≤ 0.042 + 0.088 = 0.13 < 1/2`, so `Qξ ∈ ℓ²` (`memℓp_nonlin`).
Step 1: `‖Gx‖ ≤ (ζ(2)ε + (3/√2) c(ε)(ζ(2)+1/12)) ε²` with `ε = ‖ξ‖ ≤ 0.13`. The right side increases with `ε`; at `ε = 0.13` it is `0.041850 ≤ 0.042`.
Step 2 with `ε = 0.13`: the constant is `0.727462 ≤ 0.73`. Use `π² ≤ 9.8697`, `1/√2 ≤ 0.70711`.

## 3. The fixed point
`K` is closed in the complete space `ℓ²`; `ContractingWith.exists_fixedPoint'` or Banach for the restriction to `K`. Uniqueness: `‖x-y‖ ≤ 0.73‖x-y‖`.
Rate: `x_0 = 0 ∈ K`, `‖x_m - x‖ ≤ 0.73^m ‖0 - x‖ ≤ 0.042 · 0.73^m`, by induction with `x_m ∈ K`.

## 4. `isSolution_add_iff` and Theorem 2
`δ = x + Bw`, `‖δ‖ ≤ 0.13`. By `isSolution_iff`: (8) ⟺ `Aδ + Qδ = w` in `ℓ²`. Since `A B w = w`: ⟺ `Ax + Qδ = 0` ⟺ `x = -BQδ` (apply `B`, `BA = I`; in the other direction apply `A`, `AB = I`)
⟺ `Gx = x`. The operator `A` is that of `proposition1`; its `B` is the given one by uniqueness.
Theorem 2: `w := ⟨rhs, memℓp_rhs⟩`, `B` of `proposition1`, `x` the fixed point, `δ = x + Bw`.

## Implementation notes
* The bound of `I` used in Lean is `0.748`, not `0.7516`: it leaves room for rounding `π` and `√5`.
* `π` is replaced by `3.1415` inside the cosine before the Taylor bound, so the integrated polynomial has rational coefficients (not a polynomial in `π²`).
* NOTEBOOK: the paper gives no reason for `w_k ≤ w_1/k²`; after the symmetrization `x ↦ -x` it holds pointwise.
* The upper bound of degree 8 of the cosine (`cos_le_sum_range_five`, for `x² ≤ 12`) comes from `Real.hasSum_cos` and Mathlib's `Antitone.alternating_series_le_tendsto`, applied to the series without
  its constant term (from the constant term on, the terms are not antitone for `x² > 2`). No code is copied from another project.
* `hasSum_sq_l2` is now in `LinearPart`.
