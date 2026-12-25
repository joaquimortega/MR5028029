# Blueprint: The Hörmander–Bernhardsson extremal function (MR5028029)

Source: A. Bondarenko, J. Ortega-Cerdà, D. Radchenko, K. Seip, in *Recent Advances in Approximation and Potential Theory* (2026), 77–88. The PDF is authoritative.

## Shape of the proof
1. **Linear part** (Section 3): partial fractions (Lemma 3) give `‖Ax‖² + 2⟨x,v⟩² = π²‖x‖²` (Lemma 2) and the inverse `B` (Proposition 1).
2. **Fixed point** (Section 4): `G x = -B Q(x + Bw)` is a contraction of the ball `K` (Theorem 3), so (8) has a solution `δ`, `‖δ‖ ≤ 0.13` (Theorem 2).
3. **From (8) to the extremal function** (Section 2). `t_n := n + 1/2 - δ_n`, `φ := ∏(1 - z²/t_n²)`. Then `φ ∈ PW¹` (**not in the paper**, M06); (8) says that `(Φ-Ψ)*φ₂` vanishes at the
   integers `k ≠ 0`, so it is `c φ₂`; then `c = 1` and `φ` is extremal.
4. **Uniqueness** of the extremal function (quoted in the paper from [1] = MR4802989, proved there and vendored in `PointEval/`) gives `τ_n = t_n`.

So the condition `(τ_n - n - 1/2) ∈ ℓ²` is never assumed for the extremal function: it comes from step 4.

## Modules
| File | Document | Content | Uses |
|---|---|---|---|
| `Defs` | – | definitions | PointEval.Defs |
| `PartialFractions` | M02 | Lemma 3, `∑ 1/(n+1/2)²` | – |
| `LinearPart` | M03 | Lemma 2, Proposition 1 | M02 |
| `Nonlinear` | M04 | `D`, `Q`, estimates of Steps 1 and 2, (9) | M03 |
| `FixedPoint` | M05 | Lemma 4, Theorem 3, Theorem 2, iteration | M04 |
| `Product` | M06 | the product is in `PW¹` | Defs, AnalysisToolkit |
| `SignFormula` | M07 | formula for `∫(Φ-Ψ)f` | M06 (only `apply_zero`, `pos`), PointEval.Basic |
| `SquareWave` | M08 | `∫ Ψ f = 0` | Defs, AnalysisToolkit |
| `LemmaOne` | M09 | Lemma 1 and the remark after it | M07, M08, PointEval.Convex |
| `Equation` | M10 | (7) ⟺ (8), Theorem 1 ⟺ Theorem 2 | M09 |
| `Main` | M11 | Theorem 1, the algorithm | M05, M06, M10 |
| `PointEval/*` | – | vendored from MR4802989: `𝒞_p`, existence, uniqueness, zeros, Theorem 3.6 there | AnalysisToolkit, Tau Ceti |

## Conventions
- Index `n : ℕ` is the index `n + 1` of the paper, and the same for `k`. `node n = n + 1 + 1/2`.
- Series are stated with `HasSum` where possible, so convergence is part of the statement. `halfSum` and `nonlin` are defined with `tsum`; their convergence is in `hasSum_halfSum_*` and `hasSum_nonlin`.
- `Φ = PointEval.dualFun 1 φ`, `Ψ = squareFun φ`, `Φ - Ψ = diffFun φ`, `φ₂(x) = Real.sinc (π x)`, `‖φ‖₁ = normPow 1 φ`, `𝒞₁ = pointConst 1`.
- `‖f‖₂ = √(normPow 2 f)`.

## Not formalized
(1), which is quoted from [3]; the first four zeros and "after 15 iterations" (numerical remarks; checked with Python, see NOTEBOOK.md); `t₁ ≥ 1/2` and uniform discreteness of the zeros, quoted from [1] (proved in MR4802989). `𝒞₂ = 1` is `PointEval.pointConst_two`.

The intermediate displays (`w_n ≤ w_1/n²`, (10)–(13), the norm as a supremum in the proof of Lemma 1) are steps of proofs, not separate statements. The mistakes of the paper are in `NOTEBOOK.md`.
