# M08 SquareWave — `Ψ` is orthogonal to `PW¹`

The paper: `Ψ̂ = π ĝ(ξ) ∑ δ_{πn}`, `g = χ_{(-1,1)} Ψ` (printed with `(-π,π)`; the period of `Ψ` is `2`), `ĝ(0) = 0`, so `Ψ̂ = 0` on `(-π,π)`. This formula is Poisson's summation formula. We use it on the side of `f`,
which gives the result for all of `PW¹` at once, without the density of the Schwartz functions.

## 1. `exists_summable_bound`
`f' ∈ L¹(ℝ)` (`deriv_mem_paleyWienerLp`). For `x, y ∈ [n-R, n+R]`, `|f(x)| ≤ |f(y)| + ∫_{n-R}^{n+R} |f'|`; the mean over `y` gives
`sup_{[n-R,n+R]} |f| ≤ b_n := (2R)⁻¹ ∫_{n-R}^{n+R} |f| + ∫_{n-R}^{n+R} |f'|` (take `R ≥ 1`, larger `R` is harmless; for `R < 0` the condition on `x` is empty). `∑_n ∫_{n-R}^{n+R} |g| ≤ (2⌈R⌉+1) ∫_ℝ |g|`,
or: `∑_{n} ∫_{n}^{n+1} |g| = ∫_ℝ |g|` and `[n-R, n+R]` is a union of at most `2⌈R⌉` unit intervals.

## 2. `hasSum_neg_one_zpow_mul`
`h(x) = f(x) e^{iπx}`, continuous, with the same local bounds. `𝓕 h (m) = ∫ f(x) e^{iπx} e^{-2πimx} dx = 𝓕 f (m - 1/2)`, and `|m - 1/2| ≥ 1/2`. `𝓕 f(ξ) = 0` for `|ξ| > 1/2`
(`AnalysisToolkit.fourier_eq_zero_of_mem_paleyWienerLp_one`, `2π|ξ| > π`) and by continuity of `𝓕 f` (`f ∈ L¹`, `VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hf`, tested in `scratch/rv2/Names.lean`) also for `|ξ| = 1/2`.
Poisson (`Real.tsum_eq_tsum_fourier`): `∑_m h(x+m) = ∑_m 𝓕 h(m) e^{2πimx} = 0`. As `h(x+m) = e^{iπx} (-1)^m f(x+m)`, divide by `e^{iπx}`. Absolute convergence from 1 gives `HasSum`.

## 3. `integral_mul_sign_cos`
`sgn cos πx = (-1)^n` on `(n - 1/2, n + 1/2)`. `∫_ℝ f sgn cos = ∑_n ∫_{-1/2}^{1/2} (-1)^n f(x+n) dx = ∫_{-1/2}^{1/2} ∑_n (-1)^n f(x+n) dx = 0`
(first equality: `ℝ` is the union of the unit intervals, `f` integrable; second: `∑ sup < ∞`).

## 4. `integral_squareFun_mul`
`squareFun φ x = -N⁻¹ sgn cos πx` is bounded and measurable, `f` is integrable. If `N = 0` the function is `0` in Lean and the statement is still true.

## Implementation notes
* NOTEBOOK: the paper prints `g = χ_{(-π,π)} Ψ`; the period of `Ψ` is `2`, so the interval is `(-1,1)`.
* Poisson's summation formula is applied to `x ↦ f(x) e^{iπx}`, as in §2.
* §1: the bound is on the unit intervals, `sup_{[n,n+1]} |f| ≤ ∫_n^{n+1} (|f| + |f'|)` (`norm_le_integral_norm_add_norm_deriv`), and `[n-R, n+R]` is covered by finitely many of them.
* `integrable_of_mem_PW_one` (`f ∈ PW¹` is integrable on `ℝ`) is public and also used in M09.
