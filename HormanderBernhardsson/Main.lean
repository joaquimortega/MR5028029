/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderBernhardsson.Equation
public import HormanderBernhardsson.FixedPoint

/-!
# Theorem 1: the zeros of the extremal function

The extremal function `φ₁` for `p = 1` exists and is unique, its zeros are simple and are the
points `±τ_n` with `∑ (τ_n - n - 1/2)² ≤ 0.13²` (`theorem1`); equation (8) has exactly one solution
with `‖δ‖ ≤ 0.13` (`existsUnique_isSolution`), and the fixed point iteration of Theorem 3 gives the
zeros with an error bound (`zeros_of_iteration`).

The proof: Theorem 2 gives a solution `δ` of (8); the product with zeros `±(n + 1/2 - δ_n)` is in
`PW^1` and is then the extremal function (`node_sub_eq_of_isSolution`). See Section 2 of the paper.

Module document: `blueprint/M11_Main.md`.

## Implementation notes

* The paper gives no starting point and no error bound for its fixed point iteration. The start
  `x_0 = 0` and the bound `0.042 · 0.73^m` of `zeros_of_iteration` are consequences of Theorem 3.
* The uniqueness of the solution of (8) with `‖δ‖ ≤ 0.13` follows from the uniqueness of the
  extremal function, proved in the vendored files of `PointEval`.
-/

public section

open Filter Topology PointEval MeasureTheory Set

namespace HB

/-- A function has at most one sequence of positive zeros. -/
private lemma _root_.PointEval.IsZeroSeq.unique {f : ℂ → ℂ} {s t : ℕ → ℝ} (hs : IsZeroSeq f s)
    (ht : IsZeroSeq f t) : s = t := by
  have key : ∀ s : ℕ → ℝ, IsZeroSeq f s → range s = {x : ℝ | 0 < x ∧ f x = 0} := by
    intro s hs
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨hs.pos n, hs.apply_eq_zero n⟩
    · rintro ⟨h0, hx⟩
      obtain ⟨n, h | h⟩ := (hs.2.2.2 _).1 hx
      · exact ⟨n, by exact_mod_cast h.symm⟩
      · have h' : x = -s n := by exact_mod_cast h
        linarith [hs.pos n]
  exact (StrictMono.range_inj_of_wellFoundedLT hs.1 ht.1).1 ((key s hs).trans (key t ht).symm)

/-- Every solution of (8) with `‖δ‖ ≤ 0.13` gives the zeros of the extremal function. -/
theorem node_sub_eq_of_isSolution {δ : L2Seq} (hδ : IsSolution δ) (hn : ‖δ‖ ≤ 0.13) {φ : ℂ → ℂ}
    (hφ : IsExtremal 1 φ) {τ : ℕ → ℝ} (hτ : IsZeroSeq φ τ) (n : ℕ) : τ n = node n - δ n := by
  have hb : ∀ n, |δ n| ≤ 1 / 4 := fun n ↦
    (lp.norm_apply_le_norm two_ne_zero δ n).trans (hn.trans (by norm_num))
  have hm : Memℓp (δ : ℕ → ℝ) 2 := lp.memℓp δ
  obtain ⟨hf, hz⟩ := hasForm_zeroProd hm hb
  have ht : Memℓp (fun n ↦ (node n - δ n) - node n) 2 := by
    convert hm.neg using 1
    funext n
    simp
  have he : IsExtremal 1 (zeroProd fun n ↦ node n - δ n) :=
    (hf.isExtremal_iff_isSolution (zeroProd_mem_PW hm hb) ht).2 (by simpa using hδ)
  obtain rfl := hφ.unique le_rfl he
  exact congrFun (hτ.unique hz) n

/-- **Theorem 1** for any solution of the extremal problem and any enumeration of its zeros. -/
theorem theorem1_forall {φ : ℂ → ℂ} (hφ : IsExtremal 1 φ) {τ : ℕ → ℝ} (hτ : IsZeroSeq φ τ) :
    Summable (fun n : ℕ ↦ (τ n - ((n : ℝ) + 1) - 1 / 2) ^ 2) ∧
      √(∑' n : ℕ, (τ n - ((n : ℝ) + 1) - 1 / 2) ^ 2) ≤ 0.13 := by
  obtain ⟨δ, hδ, hn⟩ := theorem2
  have h : (fun n : ℕ ↦ (τ n - ((n : ℝ) + 1) - 1 / 2) ^ 2) = fun n ↦ δ n ^ 2 := by
    funext n
    rw [node_sub_eq_of_isSolution hδ hn hφ hτ n, node]
    ring
  rw [h, (hasSum_sq_l2 δ).tsum_eq, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨(hasSum_sq_l2 δ).summable, hn⟩

/-- **Theorem 1.** The extremal function `φ₁` exists and is unique; its zeros are simple and they
are the points `±τ_n` of a strictly increasing sequence of positive numbers. The sequence `τ_n - n -
1/2` is in `ℓ²`, with norm at most `0.13`. The index `n` stands for the index `n + 1` of the paper.
-/
theorem theorem1 : ∃ (φ : ℂ → ℂ) (τ : ℕ → ℝ), IsExtremal 1 φ ∧ (∀ ψ, IsExtremal 1 ψ → ψ = φ) ∧
    HasForm φ τ ∧ IsZeroSeq φ τ ∧ (∀ z, φ z = 0 → deriv φ z ≠ 0) ∧
    Summable (fun n : ℕ ↦ (τ n - ((n : ℝ) + 1) - 1 / 2) ^ 2) ∧
    √(∑' n : ℕ, (τ n - ((n : ℝ) + 1) - 1 / 2) ^ 2) ≤ 0.13 := by
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_isExtremal (p := 1) le_rfl
  obtain ⟨τ, hτ, hprod⟩ := hφ.exists_zeros le_rfl
  obtain ⟨hsum, hle⟩ := theorem1_forall hφ hτ
  exact ⟨φ, τ, hφ, huniq, ⟨hτ.2.1, hτ.1, hprod⟩, hτ,
    fun z hz ↦ hφ.deriv_ne_zero (by norm_num) hz, hsum, hle⟩

/-- The equation (8) has exactly one solution with `‖δ‖ ≤ 0.13`. -/
theorem existsUnique_isSolution : ∃! δ : L2Seq, IsSolution δ ∧ ‖δ‖ ≤ 0.13 := by
  obtain ⟨δ, hδ, hn⟩ := theorem2
  refine ⟨δ, ⟨hδ, hn⟩, fun δ' ⟨hδ', hn'⟩ ↦ ?_⟩
  obtain ⟨φ, hφ, -⟩ := existsUnique_isExtremal (p := 1) le_rfl
  obtain ⟨τ, hτ, -⟩ := hφ.exists_zeros le_rfl
  refine lp.ext (funext fun n ↦ ?_)
  have h := node_sub_eq_of_isSolution hδ hn hφ hτ n
  have h' := node_sub_eq_of_isSolution hδ' hn' hφ hτ n
  linarith

/-- The fixed point iteration gives the zeros of the extremal function: the iterates `x_m` of the
map `G` of Theorem 3, with start `x_0 = 0`, converge to a point `x`, and `x + B w` is the sequence
`n + 1/2 - τ_n`. The choice of the start and the bound of the error are not in the paper. -/
theorem zeros_of_iteration {B : L2Seq →L[ℝ] L2Seq} (hB : HasMatrix B matB) {w : L2Seq}
    (hw : ∀ k, w k = rhs k) {φ : ℂ → ℂ} (hφ : IsExtremal 1 φ) {τ : ℕ → ℝ} (hτ : IsZeroSeq φ τ)
    (m : ℕ) :
    Summable (fun n ↦ (node n - ((fixMap B w)^[m] 0 + B w) n - τ n) ^ 2) ∧
      √(∑' n, (node n - ((fixMap B w)^[m] 0 + B w) n - τ n) ^ 2) ≤ 0.042 * 0.73 ^ m := by
  obtain ⟨x, ⟨hx, hfix⟩, -⟩ := existsUnique_fixedPoint hB hw
  have hn : ‖x + B w‖ ≤ 0.13 :=
    (norm_add_le _ _).trans ((add_le_add hx (lemma4 hB hw)).trans (by norm_num))
  have hτx := node_sub_eq_of_isSolution ((isSolution_add_iff hB hw hx).2 hfix) hn hφ hτ
  set y : L2Seq := x - (fixMap B w)^[m] 0 with hy
  have h : (fun n ↦ (node n - ((fixMap B w)^[m] 0 + B w) n - τ n) ^ 2) = fun n ↦ y n ^ 2 := by
    funext n
    rw [hτx n, hy]
    simp only [lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply]
    ring
  rw [h, (hasSum_sq_l2 y).tsum_eq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨(hasSum_sq_l2 y).summable, ?_⟩
  rw [hy, norm_sub_rev]
  exact norm_iterate_sub_le hB hw hx hfix m

end HB
