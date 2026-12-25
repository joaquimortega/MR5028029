# M02 PartialFractions — Lemma 3

**Notation.** `u_a(n) = 1/(n + a + 1/2)`, `n, a ∈ ℤ`; the denominators are never `0` (`2(n+a)+1` is odd).

**Step 1, two distinct integers.** `∑_n u_a(n) u_b(n) = 0` for `a ≠ b`.
`u_a u_b = (b-a)⁻¹ (u_a - u_b)`, so it is enough that `HasSum (u_a - u_b) 0`. The series converges absolutely, because `u_a - u_b = (b-a) u_a u_b = O(1/n²)`.
For the sum take first `b = a + 1`: `u_a(n) - u_{a+1}(n) = g(n) - g(n+1)` with `g = u_a`, and `g → 0` at `±∞`; sums over `[-N, N)` telescope. For general `b` add the consecutive
differences (induction on `|b - a|`), or say directly that `u_b(n) = u_a(n + (b-a))` and that the sum over `ℤ` of `g(n) - g(n+m)` is `0`.
Handy: for a summable family on `ℤ` the sum is the limit of the symmetric partial sums; `HasSum.of_nat_of_neg_add_one`, `Finset.sum_range_sub`, `Summable.hasSum_iff_tendsto_nat` for the two halves.

**Step 2, `r` distinct integers.** Induction on `r ≥ 2`. For `r + 1 ≥ 3`: with `a_0 ≠ a_1`,
`u_{a_0} u_{a_1} ∏_{i≥2} u_{a_i} = (a_1 - a_0)⁻¹ (u_{a_0} ∏_{i≥2} u_{a_i} - u_{a_1} ∏_{i≥2} u_{a_i})`, and both products have `r` distinct factors.
It is easier to state the induction for finsets: for `S : Finset ℤ` with `2 ≤ S.card`, `HasSum (fun n ↦ ∏ a ∈ S, u_a(n)) 0`; pick `a ≠ b` in `S` and use `S.erase a`, `S.erase b`. Then
`∏ i, f (a i) = ∏ x ∈ univ.image a, f x` by `Finset.prod_image` for injective `a`.

**Step 3, `C(a,a) = π²`.** By the shift `n ↦ n + a` (`Equiv.addRight`, `HasSum` is invariant) take `a = 0`: `∑_{n∈ℤ} 1/(n+1/2)² = π²`. The terms `n` and `-n-1` are equal, so this is
`2 ∑_{n≥0} 4/(2n+1)² = 8 · π²/8`. Library: `AnalysisToolkit.hasSum_riesz_weight` (`∑_{n∈ℤ} 4t/(π²(2n+1)²) = t`, so `∑_{n∈ℤ} 4/(2n+1)² = π²`), and
`1/(n+1/2)² = 4/(2n+1)²` finishes.

**Step 4, `C(a,b,b) = π²/(a-b)`.** `u_a u_b² = (a-b)⁻¹ (u_b² - u_a u_b)`, because `u_b - u_a = (a-b) u_a u_b`. Use Steps 1 and 3.

**Step 5, `C(a,a,b,b) = 2π²/(a-b)²`.** `u_a² u_b² = (a-b)⁻² (u_b - u_a)² = (a-b)⁻² (u_a² + u_b² - 2 u_a u_b)`. Use Steps 1 and 3.

**`hasSum_inv_node_sq`.** From Step 3 with `a = 0`: the two halves `n ≥ 0` and `n < 0` have equal sums, so `∑_{n≥0} 1/(n+1/2)² = π²/2`; take away the term `n = 0`, which is `4`.

`lemma3` is `HasSum.tsum_eq` for the four statements; for `Fin 2, 3, 4` the products are computed by `Fin.prod_univ_succ`/`simp`.

## Implementation notes
- Step 2 is an induction on the cardinality of a finite set of integers.
- Step 1: the case `0, 1` telescopes on the two halves of `ℤ`, then a shift, then induction on `b - a`.
- `C(a,a) = π²` comes from `AnalysisToolkit.hasSum_riesz_weight`.
- Names after the quality pass: `u_a(n)` is the public definition `HB.invHalf a n`, with `add_add_half_ne_zero`, `invHalf_comm`, `invHalf_add`, the reflection
  `invHalf_neg : u_a(-n) = -u_{-1-a}(n)`, `invHalf_sub_invHalf`, `hasSum_invHalf_sq` and `hasSum_invHalf_mul_invHalf` (Steps 1 and 3 together). `LinearPart` and `Nonlinear` use these.
