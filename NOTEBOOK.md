# Notebook: *The Hörmander–Bernhardsson extremal function: a preliminary study* (MR5028029)

Mistakes, clarifications and simplifications found while the paper was formalized. Pages are those of the book. All the numbered results of the paper are correct as stated; one step of the proof of Theorem 1 is missing (A.1).

## A. Corrections
1. **P. 81, the step from Theorem 2 to Theorem 1: `φ ∈ PW¹` is not proved.** Lemma 1 starts from "a function `φ` in `PW¹` of the form (5)", and it is applied to the product with the zeros `±t_n`, `t_n = n + 1/2 - δ_n`, where `δ` is the solution of (8). That
   this product is integrable on the real line and of type `π` needs a proof, and it uses that `δ` is in `ℓ²` (for a bounded perturbation it can fail). *Repair:* since `t_n ≥ n`, `|φ(z)| ≤ ∏(1+|z|²/n²) ≤ e^{π|z|}`; and on the real line the quotient of `φ` and
   `cos πx/(1-4x²) = ∏(1 - x²/(n+1/2)²)` is estimated factor by factor, with Cauchy–Schwarz and `∑_{n≠m} |δ_n|/|n-m| ≤ C‖δ‖`; so `φ(x) = O(1/(1+x²))` (`HB.zeroProd_mem_PW`, `blueprint/M06_Product.md`).
2. **P. 79, the Fourier transform of `Ψ`.** `g` must be the Fourier transform of `χ_{(-1,1)} Ψ`, not of `χ_{(-π,π)} Ψ`: the period of `Ψ` is `2`.
3. **P. 80, the first two displays of the proof of Lemma 1.** The factor on the left must be `‖φ‖₁/2`, not `1/(2‖φ‖₁)`, because `Φ - Ψ` takes the values `0` and `±2/‖φ‖₁`.
4. **P. 83, proof of Lemma 2.** `C(n,-m)` must be `C(n,-1-m)`: `1/(n-k+1/2) = -1/(k+(-1-n)+1/2)`. Both are `0` for `n, m ≥ 1`.
5. **P. 83–84, proof of Proposition 1.** The two conclusions are interchanged: the first computation (sum over `n`) is the one of `AB = I`, the second (sum over `k`) that of `BA = I`.
6. **P. 86, the formula for `α_n` in Step 2.** A parenthesis is misplaced: `α_n = π⁻¹(sin(πξ_n) - sin(πη_n)) - (ξ_n - η_n)`.
7. **P. 79.** "[1, Thm. 36]" is Theorem 3.6 of [1]; it is for `1 ≤ p < ∞`.
8. **P. 83, proof of Lemma 2.** "the second term on the right-hand side" must be "on the left-hand side": it is the term `2(∑ x_n/(n+1/2))²`.

## B. Clarifications
1. **The condition `(τ_n - n - 1/2) ∈ ℓ²` is not an assumption on the extremal function**, although the text can be read in that way. The zeros `t_n` are constructed from the solution of (8), the product is shown to be extremal, and the uniqueness of the extremal function gives `τ_n = t_n`.
2. **P. 81, "a function in `PW²` is determined by its values at the integers".** (7) gives the zeros of `(Φ-Ψ)*φ₂` at the positive integers; those at the negative ones follow because `Φ - Ψ` is even.
3. **P. 80, Plancherel–Pólya.** The points `x_n` are separated only from some `n` on, since finitely many `|n + 1/2 - t_n|` can be large. The finitely many other terms are bounded one by one.
4. **P. 80.** `Φ - Ψ` is in general not in `L¹` nor in `L²`; the convolution with `φ₂` converges absolutely by Cauchy–Schwarz.
5. **P. 83, "this is the only information needed about `B`".** The proof uses also `BA = I` (in (11)) and `AB = I` (from the fixed point back to (9)); so it needs that `A` is onto, which Lemma 2 does not give and Proposition 1 does.
6. **P. 83, proof of Lemma 2.** The identity for `‖Ax‖²` needs an argument to interchange the sums. Here: the vectors `π⁻¹(a_{·,n}, √2/(n+1/2))` are orthonormal in `ℓ² ⊕ ℝ`.
7. **P. 84, proof of Lemma 4.** The inequality `w_n ≤ w_1/n²` is true, but not for the integrands: `(x-n)⁻² ≤ n⁻²(1-x)⁻²` fails for `-1/2 ≤ x < 0`. One adds the values at `x` and `-x` first.
8. **P. 86, (13).** The matrix `D` is not symmetric; both its row sums and its column sums are at most `C`.
9. **P. 78, the numerical values.** The first four zeros are `1.44179, 2.46577, 3.47568, 4.48113` (our computation with truncations of size 200, 400 and 800): the values `1.4417, 2.4657, 3.4756, 4.4811` of the paper are truncated, not rounded. The norm of `(τ_n - n - 1/2)` is about `0.0833`. The 15 iterations of the paper are more than enough: in our computation (truncation of size 400) the error in `ℓ²` is below `10⁻⁶` after 4 iterations and at the level of the rounding after 12.
10. **P. 81, "whence `φ₂ - (Φ-Ψ)*φ₂ = 0`, and consequently `c = 1`".** The order is the other one: the integral gives `c φ(0) = φ(0)`, so `c = 1`, and then the difference is `0`.
11. **P. 87, the bound of `β_{n,k}^±` in Step 2** is right also when `ξ_n` and `η_n` have different signs, because `y cos πy` is odd and only `|ξ_n² - η_n²|/2` remains of the first part. The bound with `∫|y| dy` would not give it.
12. **P. 78, "our operator equation has a unique solution".** The solution of (8) is unique in the ball `‖δ‖ ≤ 0.13` (as p. 84 says), not in `ℓ²`: the equation (7) does not change if `t_1` and `t_3` are interchanged, which gives another solution, of norm about `2.85` (checked numerically).

## C. Changes of the argument
1. **Lemma 1.** The paper proves `f(0) = (F*f)(0)` for `f ∈ PW¹ ∩ 𝒮` and uses density. SIMPLIFICATION: with `H = (Φ-Ψ)*φ₂`, the duality that shows `H ∈ PW²` also gives `∫(Φ-Ψ)f = ∫Hf` for all `f ∈ PW²`, and `PW¹ ⊂ PW²`; then no density is needed.
2. **The Fourier transform of `Ψ`.** It is used in the form `∫ f(x) sgn cos πx dx = 0` for `f ∈ PW¹`, which follows from Poisson's formula `∑(-1)^n f(x+n) = 0`.
3. **The constant `c` (p. 81).** The paper uses that the Fourier transform of `Φ-Ψ` is constant on `(-π,π)`. The identity of C.1 gives directly `∫Φf = c f(0)` for `f ∈ PW¹`, and `f = φ` gives `c = 1`.
4. **Lemma 3.** The paper says "immediate by partial fractions". The proof here: induction on `r`, with a telescoping sum for `r = 2`.
5. **Step 2 of Theorem 3 (p. 87).** SIMPLIFICATION: `|y| ≤ ε` on the interval between `η_n` and `ξ_n` gives at once `|β_{n,k}^±| ≤ (ε + 2ε²/(1-2ε))|x_n - z_n|`, without the bound with squares and cubes.

## D. Not formalized
(1), quoted from [3]; the values of the first four zeros and the number of iterations; `t₁ ≥ 1/2` and the uniform discreteness of the zeros, which are quoted from [1] and are proved in the repository of that paper (MR4802989).
