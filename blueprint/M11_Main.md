# M11 Main — Theorem 1

## 1. `node_sub_eq_of_isSolution`
`|δ_n| ≤ ‖δ‖ ≤ 0.13 ≤ 1/4`. `t_n = λ_n - δ_n`; `ψ = zeroProd t ∈ PW¹` has the form (5) (M06), `λ_n - t_n = δ_n`, so `ψ` is extremal (M10). By `PointEval.IsExtremal.unique` (`p = 1`), `φ = ψ`.
The positive zeros of `φ` are the values of `τ` and also the values of `t`: two strictly increasing sequences with the same range are equal (`StrictMono.range_inj_of_wellFoundedLT`; `StrictMono.range_inj` is deprecated), so `τ = t`.
The points `τ_n` are the positive zeros because `IsZeroSeq` says that the zeros are `±τ_n`, with `τ_n > 0`.

## 2. `theorem1`, `theorem1_forall`
`δ` from Theorem 2. `(τ_n - n - 1/2)² = δ_n²`, summable, and `√(∑ δ_n²) = ‖δ‖ ≤ 0.13` (`lp.norm_eq_tsum_rpow` or `lp.norm_sq_eq…`; `EuclideanSpace`-like formula with `p = 2`).
Existence and uniqueness of `φ`: `PointEval.existsUnique_isExtremal`. Simple zeros: `PointEval.IsExtremal.deriv_ne_zero` (`1/2 ≤ 1`).

`existsUnique_isSolution`: existence is Theorem 2; two solutions give the same zeros `λ_n - δ_n` of `φ₁` by 1 (take `φ₁`, `τ` from `PointEval.existsUnique_isExtremal` and `IsExtremal.exists_zeros`).
The file `scratch/rv2/Chain.lean` has a checked proof of 1.

## 3. `zeros_of_iteration`
`x*` the fixed point, `δ = x* + Bw` is a solution with `‖δ‖ ≤ 0.13`, so `τ_n = λ_n - δ_n`. `λ_n - (x_m + Bw)_n - τ_n = (x* - x_m)_n`, and `‖x_m - x*‖ ≤ 0.042 · 0.73^m` (M05).

## Implementation notes
* NOTEBOOK: the start `x_0 = 0` and the bound `0.042 · 0.73^m` of `zeros_of_iteration` are not in the paper; they follow from Theorem 3.
* In the Lean file `theorem1_forall` comes before `theorem1`, which uses it.
* §1: the equality of the two sequences of positive zeros is the lemma `PointEval.IsZeroSeq.unique` (private, in `Main.lean`).
