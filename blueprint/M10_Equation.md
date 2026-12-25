# M10 Equation — (7) ⟺ (8)

Integers `k, n ≥ 1` as in the paper; `λ_n = n + 1/2`, `δ_n = λ_n - t_n`, `H = (Φ - Ψ) * φ₂` from M09, `N = ‖φ‖₁`.

## 1. `integral_sinc_sub`
For `|x| ≤ 1/2`, `x - k ≠ 0` and `sin π(x-k) = (-1)^k sin πx`. So `∫ sinc π(x-k) dx = ((-1)^k/π) ∫ sin πx/(x-k) dx`; by parts with `-cos πx/π`, whose boundary terms are `0`:
`∫ sin πx/(x-k) dx = -(1/π) ∫ cos πx/(x-k)² dx`. Total: `(-1)^{k+1}/π² ∫ cos πx/(x-k)² dx = -((-1)^k/π) w_k`.

## 2. The terms
`f(x) = φ₂(k - x) = sinc π(x-k)`, `f(-x) = sinc π(x+k)`. In `∫_{t_n}^{λ_n} (f(x) + f(-x)) dx` put `x = λ_n - y`, `y` from `0` to `δ_n`:
`sin π(λ_n - y ∓ k) = (-1)^{n+k} sin(π/2 - πy) = (-1)^{n+k} cos πy`, so
`∫_{t_n}^{λ_n} (f(x)+f(-x)) dx = ((-1)^{n+k}/π) ∫_0^{δ_n} cos πy (1/(λ_n-y-k) + 1/(λ_n-y+k)) dy`.
`δ_n` may be large for finitely many `n`; then the denominators can vanish at one or two points `y`. There `Real.sinc` is `1` and the quotient is `0` in Lean: the integrands agree except at finitely many points.

## 2b. `isSolution_iff_hasSum_sinc`, (7) ⟺ (8)
Term by term: `(-1)^n ∫_{λ_n-δ_n}^{λ_n} (…) = ((-1)^k/π) · (n-th term of (8))` by 2, and `-∫_{-1/2}^{1/2} sinc π(x-k) dx = ((-1)^k/π) w_k` by 1. Multiply the `HasSum` by the constant `(-1)^k/π ≠ 0`. No hypothesis on `δ` is needed.

## 3. `isSolution_iff`
M07 for `f` (its hypothesis is `exists_tsum_integral_le` for `f ∈ PW²`): `(N/2) H(k) - ∫_{-1/2}^{1/2} f = ∑_n (-1)^n ∫_{t_n}^{λ_n} (f(x)+f(-x)) dx = ((-1)^k/π) S_k`, where `S_k` is the sum of the series in (8);
its convergence is part of M07. With 1: `(N/2) H(k) = ((-1)^k/π) (S_k - w_k)`. As `N > 0`, `H(k) = 0 ⟺ S_k = w_k`.

## 4. `isExtremal_iff_isSolution`
(⇐) `H(k) = 0` for `k ≥ 1`. `φ` is even (the product), `Ψ` is even, so `Φ - Ψ` and `H` are even on `ℝ`: `H(k) = 0` for all integers `k ≠ 0`. With `c = H(0)`, `H - cφ₂ ∈ PW²` vanishes on `ℤ`, so it is `0`
(`AnalysisToolkit.existsUnique_mem_paleyWienerLp_two_lattice`, `t = π`, `a = 0`). Then M09.4.
(⇒) M09.5: `H = φ₂`, which vanishes at the integers `k ≠ 0`.

## Implementation notes
- `integral_sinc_sub`: fundamental theorem of calculus applied to `cos πx/(x-k)` (the integration by parts of §1; the boundary values vanish).
- The term identity holds for every real `δ_n`: the zeros of the denominators are excluded a.e.
- `isSolution_iff` goes through (7), that is, through `isSolution_iff_hasSum_sinc`.
- §3: `f` is represented in `PW²` by `exists_mem_PW_two_sinc k` (M09). §4: `sinc πm = 0` is `Real.sinc_pi_mul_intCast` (Tau Ceti).
