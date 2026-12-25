# Formalization of Bondarenko–Ortega-Cerdà–Radchenko–Seip, *The Hörmander–Bernhardsson extremal function: a preliminary study*

A Lean 4 / Mathlib formalization of

> A. Bondarenko, J. Ortega-Cerdà, D. Radchenko, K. Seip, *The Hörmander–Bernhardsson extremal function: a preliminary study*, in: Recent Advances in Approximation and Potential Theory, Springer (2026), 77–88. MR5028029.

Page and formula numbers are those of the book. The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

`PW^p` is the space of the entire functions of exponential type at most `π` that are in `L^p(ℝ)`, and `𝒞_p` is the smallest constant with `|f(0)|^p ≤ 𝒞_p ‖f‖_p^p` on it. The function `φ₁` of Hörmander and Bernhardsson is the function of `PW¹` with
`φ₁(0) = 1` and minimal `L¹` norm. Its zeros are `±τ_n`, `n ≥ 1`. The main result is `∑ (τ_n - n - 1/2)² ≤ 0.13²`.

| Paper | Lean (namespace `HB`, unless another one is given) |
|---|---|
| **Theorem 1** (p. 78): the `ℓ²` norm of `(τ_n - n - 1/2)` is at most `0.13` | `theorem1` (with existence, uniqueness, the product and simple zeros), `theorem1_forall` |
| p. 78: the fixed point iteration gives the zeros (here with an error bound) | `zeros_of_iteration` |
| p. 78: (3) has solutions for `0 < p < ∞`, of type exactly `π`; `φ₂(x) = sinc πx`, `𝒞₂ = 1` | `PointEval.exists_isExtremal`, `PointEval.IsExtremal.not_isExpTypeLE`, `PointEval.isExtremal_two_iff`, `PointEval.pointConst_two` |
| p. 78, 79: uniqueness of `φ_p`, its product, (4), for `1 ≤ p < ∞`; `𝒞_p = ‖φ_p‖_p^{-p}` for `0 < p < ∞` (quoted from [1]) | `PointEval.existsUnique_isExtremal`, `PointEval.IsExtremal.exists_zeros`, `PointEval.IsExtremal.pointConst_eq`, `PointEval.isExtremal_iff_forall_integral_mul_dualFun` |
| p. 79: the Fourier transform of `Ψ` vanishes on `(-π, π)` | `integral_squareFun_mul` |
| **Lemma 1** (p. 79), and the remark after it (p. 81) | `lemma1`, `HasForm.isExtremal_of_conv_eq` |
| p. 81: the integration by parts, (7) ⟺ (8) | `integral_sinc_sub`, `isSolution_iff_hasSum_sinc` |
| p. 81: Theorem 1 ⟺ Theorem 2 | `HasForm.isExtremal_iff_isSolution` |
| not in the paper: the product with the zeros `±(n + 1/2 - δ_n)` is in `PW¹` if `δ ∈ ℓ²` and `abs δ_n ≤ 1/4` | `zeroProd_mem_PW` |
| **Theorem 2** (p. 81): (8) has a solution with `‖δ‖ ≤ 0.13`, and only one with this bound | `theorem2`, `existsUnique_isSolution` |
| **Lemma 2** (p. 82), and the remark after it | `lemma2`, `norm_eq_of_tsum_eq_zero` |
| **Lemma 3** (p. 82), and the convergence of the series | `lemma3`, `hasSum_halfSum_of_injective`, `hasSum_halfSum_two`, `hasSum_halfSum_three`, `hasSum_halfSum_four` |
| **Proposition 1** (p. 83): the inverse of `A` | `proposition1` |
| **Theorem 3** (p. 84): `G` is a contraction of `K`; the sequences `w` and `Q(δ)` are well defined | `theorem3`, `memℓp_rhs`, `hasSum_nonlin` |
| **Lemma 4** (p. 84) | `lemma4` |

The definitions are in [`HormanderBernhardsson/Defs.lean`](HormanderBernhardsson/Defs.lean) and [`HormanderBernhardsson/PointEval/Defs.lean`](HormanderBernhardsson/PointEval/Defs.lean). The index `n : ℕ` stands for the index `n + 1` of the paper.

**Hypotheses from the literature: none.** What the paper quotes from [1] (Brevig, Chirre, Ortega-Cerdà, Seip, *Point evaluation in Paley–Wiener spaces*, MR4802989) is proved in `HormanderBernhardsson/PointEval/`, which is copied from the
[formalization of that paper](https://github.com/joaquimortega/MR4802989). The inequality of Plancherel and Pólya and the theorem of Paley and Wiener come from AnalysisToolkit.

**Not formalized**
- The numerical bounds (1) for `𝒞₁`, quoted from Hörmander and Bernhardsson.
- The numerical values of the first four zeros, and "after 15 iterations". They were checked with Python (`NOTEBOOK.md`, B.9).
- `t₁ ≥ 1/2` and the uniform discreteness of the zeros of `φ_p`, quoted from [1] and not used. They are proved in the formalization of [1].

## What the formalization found

All the numbered results are correct. [`NOTEBOOK.md`](NOTEBOOK.md) has the full list; the main points:

- **A gap in the step from Theorem 2 to Theorem 1** (A.1): Lemma 1 is applied to the product with the zeros `±(n + 1/2 - δ_n)`, but the paper does not prove that this product is in `PW¹`. It is, because `δ` is in `ℓ²`: the product is `O(1/(1+x²))` on the real line.
- **The condition `(τ_n - n - 1/2) ∈ ℓ²` is not assumed for the extremal function** (B.1): it follows from the uniqueness of the extremal function.
- Misprints: the interval in the definition of `g` (A.2), the factor `‖φ‖₁/2` in the proof of Lemma 1 (A.3), `AB = I` and `BA = I` interchanged in the proof of Proposition 1 (A.5), and four more.

A corrected version of the paper is [`fixed/hormander_bernhardsson_fixed.pdf`](fixed/hormander_bernhardsson_fixed.pdf).

## Status

**No `sorry`.** The library depends only on `propext`, `Classical.choice` and `Quot.sound`, and the theorems have no hypothesis from the literature. The 32 theorems of
[`comparator/challenge.json`](comparator/challenge.json) are accepted by [comparator](https://github.com/leanprover/comparator) against the self-contained file
[`HormanderBernhardssonChallenge.lean`](HormanderBernhardssonChallenge.lean) (see [`comparator/README.md`](comparator/README.md)). The library (7018 lines, 17 files) builds without warnings with the Mathlib standard
linter set, and `#lint` reports no error; see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, and the library [AnalysisToolkit](https://github.com/joaquimortega/AnalysisToolkit) `v0.4.0` (private repository), which fixes the versions of the other two.

```sh
lake exe cache get
lake build HormanderBernhardsson   # the Tau Ceti modules used are compiled on the first build
```

## Repository

| Path | Content |
|---|---|
| `HormanderBernhardsson/` | the formalization, one file per module (`blueprint/README.md`) |
| `HormanderBernhardsson/PointEval/` | the part of the formalization of MR4802989 that is used |
| `HormanderBernhardssonChallenge.lean`, `HormanderBernhardssonSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | detailed proof of each module, guides for the agents |
| `reviews/` | reports of the independent referees |
| `NOTEBOOK.md` | corrections, clarifications and changes of the argument |
| `fixed/hormander_bernhardsson_fixed.pdf` | corrected version of the paper |
| `formalization.yaml` | metadata |

License: Apache 2.0.
