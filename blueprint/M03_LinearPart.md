# M03 LinearPart — Lemma 2 and Proposition 1

`a_{k,n} = 1/(n+k+1/2) + 1/(n-k+1/2) = 2(n+1/2)/((n+1/2)² - k²)`, for `k, n ∈ ℤ`. Symmetries: `a_{-k,n} = a_{k,n}`, `a_{k,-1-n} = -a_{k,n}`. In Lean the entry of row `k` and column `n`
is `coeff (k+1) (n+1)`. Below, `k, n, m` are the integers of the paper.

## 1. Columns (`hasSum_matA_mul_matA`), `n, m ≥ 1`
As a function of `k`: `a_{k,n} = u_n(k) - u_{-1-n}(k)`, because `1/(n-k+1/2) = -1/(k + (-1-n) + 1/2)`. So
`∑_{k∈ℤ} a_{k,n} a_{k,m} = C(n,m) - C(n,-1-m) - C(-1-n,m) + C(-1-n,-1-m) = 2 C(n,m) = 2π² δ_{n,m}`:
the two middle terms are `0` since `n ≠ -1-m`; also `C(-1-n,-1-m)` is `π²` or `0` as `C(n,m)`. (The paper writes `C(n,-m)`; it must be `C(n,-1-m)`; both are `0`, so there are no consequences.)
The summand is even in `k`, and for `k = 0` it is `4/((n+1/2)(m+1/2))`. So `∑_{k≥1} = (2π²δ - 4/(..))/2 = π²δ_{n,m} - 2/((n+1/2)(m+1/2))`.
For an even family on `ℤ` with sum `S`: `∑_{k≥1} f(k) = (S - f 0)/2` (`HasSum.of_nat_of_neg` and its converse, or split `ℤ` with `Int.even`-type lemmas; prove it once as a private lemma).

## 2. The operator (`exists_hasMatrix_matA`)
Let `E = L2Seq × ℝ` with the `ℓ²` norm (`WithLp 2 (L2Seq × ℝ)`), or `ℓ²(Option ℕ)`. By 1, the vectors `e_n = π⁻¹ (a_{·,n}, √2/(n+1/2))` are orthonormal in `E`: the columns are in `ℓ²` by 1 with `n = m`.
`OrthogonalFamily.linearIsometry` (or `Orthonormal` with it, `Mathlib.Analysis.InnerProductSpace.l2Space`) gives a linear isometry `V : ℓ² → E` with `V x = ∑ x_n e_n` (`hasSum_linearIsometry`).
`A := π · (first component) ∘ V`. The coordinate `k` is a continuous functional, so `(A x)_k = ∑ a_{k,n} x_n` as a `HasSum`; the second component gives `√2 π⁻¹ ∑ x_n/(n+1/2)`, with `HasSum`.
`‖V x‖ = ‖x‖` is the identity `‖A x‖² + 2(∑ x_n/(n+1/2))² = π²‖x‖²`.
(Paper: the same identity from `∑_k a_{k,n} a_{k,m}`, without saying why the double series can be rearranged.)

## 3. Lemma 2
Upper bound: drop the square. Lower bound: by Cauchy–Schwarz, `(∑ x_n/(n+1/2))² ≤ (π²/2 - 4)‖x‖²` (`hasSum_inv_node_sq`), so `‖A x‖² ≥ (π² - π² + 8)‖x‖² = 8‖x‖²`.
`HasMatrix.unique`: the coordinates agree (`HasSum.unique`). `norm_eq_of_tsum_eq_zero`: the identity, with uniqueness.

## 4. Rows (`hasSum_matA_row`), `k, j ≥ 1`
`a_{k,n} = u_k(n) + u_{-k}(n)`. Also `(2n+1)⁻² = 1/(4(n+1/2)²)` and `a_{k,n} a_{j,n}/(4(n+1/2)²) = u_k u_{-k} u_j u_{-j}`, because `a_{k,n} = 2(n+1/2) u_k(n) u_{-k}(n)`. The family is invariant under
`n ↦ -1-n`; the terms `n = 0` and `n = -1` are `0`, since `1 - (2n+1)⁻² = 0` there. So `∑_{n≥1} = (1/2) ∑_{n∈ℤ}`, and
`∑_{n≥1} a_{k,n} a_{j,n}(1-(2n+1)⁻²) = ½ (C(k,j) + C(k,-j) + C(-k,j) + C(-k,-j) - C(k,j,-k,-j))`.
For `k ≠ j` the integers `k, -k, j, -j` are distinct: `0`. For `k = j`: `½ (2π² - 2π²/(2k)²) = π²(1 - (2k)⁻²)`, with `C(k,-k) = 0` and `C(k,k,-k,-k) = 2π²/(2k)²`.

## 5. Columns with weights (`hasSum_matA_column`), `m, n ≥ 1`
`1/(1-(2k)⁻²) = 4k²/(4k²-1) = 1 + ¼ (1/(k-1/2) - 1/(k+1/2)) = 1 + ¼ (u_{-1}(k) - u_0(k))`, for `k ≠ 0`; the last expression is `0` for `k = 0`, so with it the term `k = 0` of the family
on `ℤ` vanishes, and the family is even. With `a_{k,m} = u_m(k) - u_{-1-m}(k)`:
`∑_{k≥1} = ½ [C(m,n) - C(m,-1-n) - C(-1-m,n) + C(-1-m,-1-n)] + ⅛[C(-1,m,n) - C(-1,m,-1-n) - C(-1,-1-m,n) + C(-1,-1-m,-1-n)] - ⅛[the same with 0 in place of -1]`.
`-1` and `0` are different from `m, n, -1-m, -1-n`. For `m ≠ n` everything is `0`. For `m = n`:
`π² + (π²/8) [1/(-1-n) + 1/n - 1/(-n) - 1/(n+1)] = π² + (π²/4)(1/n - 1/(n+1)) = π²(1 + 1/(4n(n+1))) = π² (2n+1)²/(4n(n+1)) = π²/(1-(2n+1)⁻²)`, by `C(a,b,b) = π²/(a-b)`.

## 6. Proposition 1
`D₁ = diag(1-(2n+1)⁻²)`, `D₂ = diag(1/(1-(2k)⁻²))`: bounded diagonal operators of `ℓ²` (`lp.mapCLM`, `norm_mapCLM_le` in `Mathlib/Analysis/Normed/Lp/lpHolder.lean`; entries of `A†` by `lp.hasSum_inner`; entries in `[0,1]` and `[1, 4/3]`). `B := π⁻² D₁ ∘ A† ∘ D₂`, with `A†` the adjoint
(`ContinuousLinearMap.adjoint`). `(A† y)_n = ⟨A e_n, y⟩ = ∑_k a_{k,n} y_k`, so `HasMatrix B matB`.
- `A B = I`: by 4, `⟨A D₁ A† e_k, e_j⟩ = ⟨D₁ A† e_k, A† e_j⟩ = ∑_n (1-(2n+1)⁻²) a_{k,n} a_{j,n} = π²(1-(2k)⁻²) δ_{k,j}`.
- `B A = I`: by 5, `⟨A† D₂ A e_n, e_m⟩ = ⟨D₂ A e_n, A e_m⟩ = π²/(1-(2n+1)⁻²) δ_{n,m}`.
Two bounded operators that agree on the vectors `lp.single 2 i 1` are equal (`lp.ext_continuousLinearMap`). (The paper has the two conclusions interchanged.)
`HasMatrix.norm_apply_le`: `B` is the operator of Proposition 1 by uniqueness, and `2√2‖B x‖ ≤ ‖A B x‖ = ‖x‖`.

## Implementation notes
- NOTEBOOK: the paper obtains `‖Ax‖² + 2(∑ x_n/(n+1/2))² = π²‖x‖²` from the sums `∑_k a_{k,n} a_{k,m}` without justifying the interchange of the double series; here it is the isometry of §2.
- NOTEBOOK: in the proof of Proposition 1 the paper interchanges the conclusions: the row sums give `AB = I`, the column sums give `BA = I`.
- NOTEBOOK: misprint without consequences on p. 83: `C(n,-m)` must be `C(n,-1-m)`; both are `0`.
- Deviation from §6: `AB = I` and `BA = I` are checked entrywise, from `B e_j = (b_{n,j})_n` (`HasMatrix`), with the row and column sums of §§4, 5, instead of the inner products
  `⟨D₁A†e_k, A†e_j⟩`, `⟨D₂Ae_n, Ae_m⟩`. The same sums are used.
- `u_a` is `invHalf` of `PartialFractions`. `hasSum_sq_l2` (squares of an element of `ℓ²`) is stated here; membership in `ℓ²` comes from `TauCeti.memℓp_two_iff_summable_sq`.
- §5 is split: `hasSum_coeff_mul_coeff_mul_invHalf_of_ne`, `..._self` (sums with `u_c`, `c = -1, 0`), `hasSum_coeff_mul_coeff_weighted` (sum over `ℤ`), `inv_one_sub_one_div_sq` (the weight).
- §6 is split: `HasMatrix.apply_single`, `HasMatrix.adjoint`, `ext_apply_single`, the bounds of the weights, `exists_hasMatrix_matB`. The diagonal operators are `lp.diagonalCLM` of Tau Ceti
  (`TauCeti/Analysis/Normed/Lp/Diagonal/Basic.lean`), not a local construction on `lp.mapCLM`.
