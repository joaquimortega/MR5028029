# M04 Nonlinear — the estimates of `B Q`

Integers `n, k ≥ 1` as in the paper; `T₊ = n + 1/2 + k`, `T₋ = n + 1/2 - k`. Both are half-integers, so `|T| ≥ 1/2`. For `ξ ∈ ℓ²`, `|ξ_n| ≤ ‖ξ‖` (`lp.norm_apply_le_norm`).

## 1. The operator `D` (`exists_hasMatrix_matD`)
`d_{n,k} = T₊⁻² + T₋⁻² ≥ 0`. Schur test with constant weights:
- fixed `k`: `∑_n T₊⁻² ≤ ∑_{j≥2} (j+1/2)⁻² = π²/2 - 4 - 4/9 ≤ 1/2` (needs `π² ≤ 9.88`), and `∑_n T₋⁻² ≤ ∑_{j∈ℤ} (j+1/2)⁻² = π²` (`n ↦ n - k` is injective; M02 Step 3);
- fixed `n`: `∑_k (T₊⁻² + T₋⁻²) ≤ π²`, since the integers `n + k`, `n - k`, `k ≥ 1`, are all different.
So `∑_{k,n} d_{n,k} |q_k| |v_n| ≤ (1/2 + π²) ‖q‖ ‖v‖` (Cauchy–Schwarz for the measure `d_{n,k}`: `(∑_n d v_n)² ≤ (∑_n d)(∑_n d v_n²)`, then sum in `k`), and `D` is bounded by `1/2 + π²`.
(The matrix is not symmetric: the paper bounds both sums by the same `C` without a comment.) Tau Ceti has a Schur test in `ℝ≥0∞`: `TauCeti.MeasureTheory.Integral.SchurTest`, `lintegral_rpow_lintegral_mul_le`; the direct proof may cost the same.

## 2. The algebra
For `|y| < 1/2 ≤ |T|`:
`cos πy/(T-y) - 1/T = (cos πy - 1)/T + T⁻² · (1 + (y/T)/(1-y/T)) · y cos πy`.
(`1 + (y/T)/(1-y/T) = T/(T-y)`, and `y T/(T²(T-y)) + 1/T = 1/(T-y)`.)
Integrate over `[0, ξ_n]`: with `α_n = ∫_0^{ξ_n}(cos πy - 1) dy = sin(πξ_n)/π - ξ_n` and `β^±_{n,k} = ∫_0^{ξ_n} (1 + (y/T_±)/(1-y/T_±)) y cos πy dy`, the `n`-th term of `(Qξ)_k` is
`a_{k,n} α_n + β⁺/T₊² + β⁻/T₋²`.

## 3. Pointwise bounds
- `|cos πy - 1| ≤ π²y²/2` (`Real.one_sub_sq_div_two_le_cos`), so `|∫_η^ξ (cos πy - 1)| ≤ (π²/6)|ξ³ - η³|`, and `|α_n| ≤ (π²/6)|ξ_n|³`.
- `|y/T| ≤ 2|y|`, so `|(y/T)/(1-y/T)| ≤ 2|y|/(1-2|y|)`, and `|β^±| ≤ ∫_0^{|ξ_n|} (y + 2y²/(1-2|ξ_n|)) dy = ξ_n²/2 + 2|ξ_n|³/(3(1-2|ξ_n|)) ≤ c(ε) ξ_n²` for `|ξ_n| ≤ ε < 1/2`.

## 4. `ℓ²`, `hasSum_nonlin`, `memℓp_nonlin`, `isSolution_iff`
`α ∈ ℓ²` (`|α_n| ≤ (π²/6)|ξ_n|`, since `|ξ_n| ≤ 1`), so `∑_n a_{k,n} α_n = (Aα)_k` converges. `(ξ_n²) ∈ ℓ²` with norm at most `‖ξ‖²` (`∑ ξ_n⁴ ≤ (∑ ξ_n²)²`), so
`r_k = ∑_n (β⁺/T₊² + β⁻/T₋²)` converges absolutely, `|r_k| ≤ c(ε) (D(ξ²))_k` and `r ∈ ℓ²`, `‖r‖ ≤ c(ε)‖D(ξ²)‖`. So `Qξ = Aα + r`, in `ℓ²`.
`isSolution_iff`: the integrand of (8) is the integrand of `Q` plus `a_{k,n}`, and `∫_0^{δ_n} a_{k,n} dy = a_{k,n} δ_n`. Both series converge, so the sum of (8) is `(Aδ)_k + (Qδ)_k`; `HasSum.unique`.
Interval integrability: the integrands are continuous on `|y| ≤ |δ_n| < 1/2`.

## 5. Step 1 (`norm_apply_nonlin_le`), `ε = ‖ξ‖`
`B Q ξ = B A α + B r = α + B r` (`B A = I`, `HasMatrix.unique`). `‖α‖ ≤ (π²/6) ε³` (`∑ ξ_n⁶ ≤ ε⁶`). `‖B r‖ ≤ (2√2)⁻¹ c(ε) (1/2 + π²) ε²`, and
`(2√2)⁻¹ (1/2 + π²) = (3/√2)(π²/6 + 1/12)`. `cEps` is increasing in `ε`, not needed here because `ε = ‖ξ‖` and `|ξ_n| ≤ ε`.
`toL2 (nonlin ξ)` has the coordinates `nonlin ξ` by `memℓp_nonlin` (`dite_eq_left`; `dif_pos` is deprecated).

## 6. Step 2 (`norm_apply_nonlin_sub_le`)
The same with `∫_{η_n}^{ξ_n}`. `|α_n| ≤ (π²/6)|ξ_n³ - η_n³| ≤ (π²ε²/2)|ξ_n - η_n|`. For `β`: on the interval between `η_n` and `ξ_n`, `|y| ≤ ε`, so directly
`|β^±| ≤ (ε + 2ε²/(1-2ε)) |ξ_n - η_n|`. (The paper passes through `|ξ_n² - η_n²|/2 + 2|ξ_n³ - η_n³|/(3(1-2ε))`, which is also right, because `y cos πy` is odd. The direct bound is shorter.)
Then `‖B Qξ - B Qη‖ ≤ ‖α‖ + (2√2)⁻¹ (1/2+π²)(ε + 2ε²/(1-2ε)) ‖ξ-η‖`, with `D` applied to `(|ξ_n - η_n|)_n`.

## Implementation notes
- The remainder is written `y cos πy / (T (T - y))`, which is the integrand `T⁻² (1 + (y/T)/(1-y/T)) y cos πy` of §2 and of the paper.
- §3, §6: the remainders `β^±` are bounded directly, without `|ξ_n² - η_n²|` and `|ξ_n³ - η_n³|` as on p. 87 (the paper's bound is right); `|α_n| ≤ (π²ε²/2)|ξ_n - η_n|` is obtained directly too
  (SIMPLIFICATION).
- NOTEBOOK: the display for `α_n` in Step 2 (p. 86) has a misplaced parenthesis: it must be `π⁻¹ (sin πξ_n - sin πη_n) - (ξ_n - η_n)`.
- §4: `α ∈ ℓ²` uses `|α_n| ≤ (π²/6) ε² |ξ_n|`, and `D` is applied to `(c(ε) ξ_n²)_n`.
- The integrand of the `n`-th term is the private `qTerm`. Both steps go through `integral_qTerm_eq`, `abs_integral_qTerm_sub_le` (from a bound of `β^±` to the bound by `d_{n,k}`) and `assembly`;
  the pointwise bounds are `abs_integral_cos_sub_one_le`, `abs_integral_rem_le` (Step 1), `abs_integral_cos_sub_one_sub_le`, `abs_integral_rem_sub_le` (Step 2).
- `coeFn_toL2` (coordinates of `toL2 f` for `f ∈ ℓ²`) is public.
