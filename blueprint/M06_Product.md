# M06 Product — the product with zeros `±(n + 1/2 - δ_n)` is in `PW¹`

**Not in the paper.** Lemma 1 asks that `φ ∈ PW¹`, and the end of Section 2 applies it to the product with zeros `±(n+1/2-δ_n)`, `δ` a solution of (8), without a proof that the product is in `PW¹`.
`λ_n = node n = n + 3/2` (Lean index), `t_n = λ_n - δ_n`, `δ ∈ ℓ²`, `|δ_n| ≤ 1/4`.

## 1. Elementary
`HasForm.apply_zero`: all factors are `1` at `z = 0`. `HasForm.pos`: monotonicity. `tendsto_atTop_of_memℓp`: `t_n - λ_n → 0` and `λ_n → ∞`.
`t_n ≥ n + 5/4 > 0`, `t_{n+1} - t_n ≥ 1 - 1/2 > 0`. `∑ |z²/t_n²| < ∞`, so the product converges for every `z` (`multipliable_one_add_of_summable`, …), and it is `≠ 0` if no factor is `0`
(`tprod_one_add_ne_zero_of_summable`). A factor is `0` iff `z = ±t_n`. This gives `hasForm_zeroProd`.

## 2. Entire, of type `π`
The product converges locally uniformly on `ℂ` (`|z²/t_n²| ≤ R²/(n+1)²` on `|z| ≤ R`), so it is entire (`Summable.hasProdLocallyUniformlyOn_nat_one_add` on a ball, then `TendstoLocallyUniformlyOn.differentiableOn`).
`|φ(z)| ≤ ∏ (1 + |z|²/t_n²) ≤ ∏_{j≥1} (1 + |z|²/j²) = sinh(π|z|)/(π|z|) ≤ e^{π|z|}`, because `t_n ≥ n + 1`. For the third step: Euler's product `Complex.tendsto_euler_sin_prod` at `z = i r`;
`sinh s ≤ s e^s` for `s ≥ 0`. So `isExpTypeLE_of_norm_le`.

## 3. The bound on the real line: `|φ(x)| ≤ C/(1+x²)`
`ψ(x) := cos πx/(1-4x²) = ∏_n (1 - x²/λ_n²)`: Euler's product of the cosine without its first factor (`Complex.hasProd_euler_cos_prod`, module `TauCeti.Analysis.SpecialFunctions.Trigonometric.EulerCosineProd`).
Take `x ≥ 0` (both sides are even), `x ∉ {1/2} ∪ {λ_n}`; the other points follow by continuity (the set of allowed points is dense and the inequality is closed).
Then `φ(x) = ψ(x) ∏_n q_n(x)`, `q_n(x) = (1 - x²/t_n²)/(1 - x²/λ_n²) = (λ_n²/t_n²) · (t_n² - x²)/(λ_n² - x²)`; it is enough to bound `|ψ(x)| ∏_{n<N} |q_n(x)|` uniformly in `N`: here `ψ(x) ≠ 0`, `∏_{n<N}(1-x²/t_n²) = ψ_N(x) ∏_{n<N} q_n(x)` with `ψ_N` the partial product of `ψ`, and `ψ_N(x)/ψ(x) → 1`.

(a) `λ_n²/t_n² = (1 + δ_n/t_n)² ≤ exp(2|δ_n|/t_n)`, and `∑ |δ_n|/t_n ≤ ‖δ‖ (∑ 1/(n+1)²)^{1/2}`.

(b) `|(t_n² - x²)/(λ_n² - x²)| ≤ 1 + |δ_n|(2λ_n + 1/4)/(|λ_n - x|(λ_n + x)) ≤ 1 + 3|δ_n|/|λ_n - x|`.

(c) If `x ≥ 1` let `m` be an index with `|x - λ_m| ≤ 1/2`. For `n ≠ m`, `|λ_n - x| ≥ |n-m| - 1/2 ≥ |n-m|/2`. So by Cauchy–Schwarz
`∏_{n≠m} (1 + 3|δ_n|/|λ_n-x|) ≤ exp(6 ∑_{n≠m} |δ_n|/|n-m|) ≤ exp(6‖δ‖ (2ζ(2))^{1/2})`: independent of `x` and `m`.
If `0 ≤ x < 1`, then `λ_n - x ≥ n + 1/2 ≥ (n+1)/2` for all `n`, and the same bound holds for the whole product, without an exceptional index.

(d) The exceptional factor, `x ≥ 1`: `|cos πx| = |sin π(x-λ_m)| ≤ π|x-λ_m|`, so
`|ψ(x)| |t_m² - x²|/|λ_m² - x²| ≤ π |t_m - x| (t_m + x)/((λ_m + x)|4x²-1|) ≤ π · (3/4) · 2/(4x²-1)`. If `N ≤ m` there is no such factor and `|ψ(x)| ≤ 1/(4x²-1)`. And `4x² - 1 ≥ (3/2)(1+x²)` for `x ≥ 1`.
For `0 ≤ x < 1`: `|cos πx| = |sin π(x-1/2)| ≤ π|x-1/2|`, so `|ψ(x)| ≤ π/(2(1+2x)) ≤ π/2 ≤ π/(1+x²)`.

Together: `|φ(x)| ≤ C/(1+x²)`.

## 4. `PW¹`
Integrable on `ℝ` (`integrable_inv_one_add_sq`), entire, of type `π`: `mem_paleyWienerLp_iff`; `ENNReal.ofReal 1 = 1`.

## Implementation notes
(`HormanderBernhardsson/Product.lean`; the paper has no proof here, so these are differences from the document above.)
- `tendsto_atTop_of_memℓp` uses only `t_n - λ_n ≥ -(1 + ∑ (t_n - λ_n)²)`, not the limit `t_n - λ_n → 0`.
- §2: the type `π` comes from Euler's cosine product at `i|z|`: `t_n ≥ n + 1/2`, so `|φ(z)| ≤ ∏ (1 + 4|z|²/(2n+1)²) = cosh π|z| ≤ e^{π|z|}`. No sine product, no case `z = 0` (SIMPLIFICATION).
- §3: one index `m = ⌊x - 1⌋ ≥ -1` with `|x - (m + 3/2)| ≤ 1/2` covers `0 ≤ x < 1` (`m = -1`) and `x ≥ 1`. The excluded points are all the half-integers.
- §3: `2ab ≤ a² + b²` replaces Cauchy–Schwarz, and `∑_{n ≠ m} (n-m)⁻² ≤ S := ∑_{k ∈ ℤ} k⁻²`. The constant is `C = π exp(4(∑ δ_n² + S))`.
- `Memℓp → Summable (·²)` is `TauCeti.memℓp_two_iff_summable_sq`; the bound of the cosine at `i|z|` is `TauCeti`'s `Complex.norm_cos_le_exp_abs_im`.
- §3 is split into `tendsto_prod_one_sub_sq_div_node_sq` (the partial products of `ψ`), `norm_prod_one_sub_sq_div_eq` (the factorization of the partial products), `prod_sq_node_div_le` (a) and
  `abs_cos_mul_prod_le` ((c) and (d)).
- The file also has `node_pos`, `strictMono_node`, `tendsto_node_atTop` and `HasForm.exists_ofReal` (`φ` is real on `ℝ`), used by M07 and M09.
