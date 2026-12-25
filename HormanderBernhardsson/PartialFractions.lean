/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderBernhardsson.Defs
import AnalysisToolkit.PaleyWiener.RieszInterpolation

/-!
# Lemma 3: the sums `C(a_1, …, a_r)`

This file proves Lemma 3 of the paper: for integers `a_1, …, a_r` the sum
`C(a_1, …, a_r) = ∑_{n ∈ ℤ} 1 / ((n + a_1 + 1/2) ⋯ (n + a_r + 1/2))` is `0` if the `a_i` are
distinct and `r ≥ 2`, and `C(a, a) = π²`, `C(a, b, b) = π² / (a - b)`,
`C(a, a, b, b) = 2π² / (a - b)²`. Module document: `blueprint/M02_PartialFractions.md`.

All the sums are written with the terms `invHalf a n = 1 / (n + a + 1/2)`. The induction on `r` is
made for finite sets of integers; the case `r = 2` comes from the telescoping series
`∑ (invHalf a n - invHalf b n) = 0`. The value `C(a, a) = π²` comes from
`AnalysisToolkit.hasSum_riesz_weight`.
-/

public section

open Filter Topology

namespace HB

/-- The term `1 / (n + a + 1/2)`, denoted `u_a(n)` in the module document. -/
@[expose] noncomputable def invHalf (a n : ℤ) : ℝ := 1 / ((n : ℝ) + a + 1 / 2)

/-- The denominator of `invHalf a n` does not vanish. -/
theorem add_add_half_ne_zero (a n : ℤ) : (n : ℝ) + a + 1 / 2 ≠ 0 := by
  intro h
  have h2 : ((2 * (n + a) + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
  have h3 : 2 * (n + a) + 1 = 0 := by exact_mod_cast h2
  omega

/-- `invHalf a n` is symmetric in `a` and `n`. -/
theorem invHalf_comm (a n : ℤ) : invHalf a n = invHalf n a := by
  rw [invHalf, invHalf, add_comm (n : ℝ)]

/-- A shift of the variable is a shift of the index. -/
theorem invHalf_add (a c n : ℤ) : invHalf a (n + c) = invHalf (a + c) n := by
  simp only [invHalf]
  push_cast
  ring

/-- The reflection `u_a(-n) = -u_{-1-a}(n)`. -/
theorem invHalf_neg (a n : ℤ) : invHalf a (-n) = -invHalf (-1 - a) n := by
  simp only [invHalf]
  rw [← div_neg_eq_neg_div]
  congr 1
  push_cast
  ring

/-- `u_a - u_b = (b - a) u_a u_b`. -/
theorem invHalf_sub_invHalf (a b n : ℤ) :
    invHalf a n - invHalf b n = ((b : ℝ) - a) * (invHalf a n * invHalf b n) := by
  have ha := add_add_half_ne_zero a n
  have hb := add_add_half_ne_zero b n
  unfold invHalf
  rw [div_sub_div _ _ ha hb, div_mul_div_comm, mul_one (1 : ℝ), mul_one_div]
  congr 1
  ring

/-- `∑_{n ∈ ℤ} 1 / (n + a + 1/2)² = π²`. -/
theorem hasSum_invHalf_sq (a : ℤ) : HasSum (fun n ↦ invHalf a n ^ 2) (Real.pi ^ 2) := by
  have h0 : HasSum (fun n ↦ invHalf 0 n ^ 2) (Real.pi ^ 2) := by
    refine (AnalysisToolkit.hasSum_riesz_weight (Real.pi ^ 2)).congr_fun fun n ↦ ?_
    have h : 2 * (n : ℝ) + 1 = 2 * (n + 1 / 2) := by ring
    rw [mul_comm 4, mul_div_mul_left _ _ (pow_ne_zero 2 Real.pi_ne_zero), h, mul_pow,
      show (2 : ℝ) ^ 2 = 4 by norm_num, div_mul_cancel_left₀ (four_ne_zero' ℝ)]
    simp only [invHalf, Int.cast_zero, add_zero]
    rw [div_pow, one_pow, one_div]
  refine ((Equiv.addRight a).hasSum_iff.2 h0).congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.coe_addRight, invHalf_add, zero_add]

private lemma summable_invHalf_mul (a b : ℤ) : Summable (fun n ↦ invHalf a n * invHalf b n) := by
  refine Summable.of_norm_bounded
    ((hasSum_invHalf_sq a).summable.add (hasSum_invHalf_sq b).summable) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor <;>
    nlinarith [sq_nonneg (invHalf a n - invHalf b n), sq_nonneg (invHalf a n + invHalf b n),
      sq_nonneg (invHalf a n), sq_nonneg (invHalf b n)]

private lemma tendsto_invHalf (a : ℤ) : Tendsto (fun n : ℕ ↦ invHalf a n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ) + ((a : ℝ) + 1 / 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine h.inv_tendsto_atTop.congr fun n ↦ ?_
  simp [invHalf, add_assoc]

private lemma hasSum_invHalf_sub_succ_zero : HasSum (fun n ↦ invHalf 0 n - invHalf 1 n) 0 := by
  have hs : Summable (fun n ↦ invHalf 0 n - invHalf 1 n) :=
    ((summable_invHalf_mul 0 1).mul_left (((1 : ℤ) : ℝ) - (0 : ℤ))).congr fun n ↦
      (invHalf_sub_invHalf 0 1 n).symm
  have h1 : HasSum (fun n : ℕ ↦ invHalf 0 n - invHalf 1 n) (invHalf 0 0) := by
    refine ((hs.comp_injective Nat.cast_injective).hasSum_iff_tendsto_nat).2 ?_
    have h (N : ℕ) : ∑ i ∈ Finset.range N, (invHalf 0 (i : ℤ) - invHalf 1 (i : ℤ)) =
        invHalf 0 0 - invHalf 0 N := by
      have hsub := Finset.sum_range_sub' (fun i : ℕ ↦ invHalf 0 (i : ℤ)) N
      rw [Nat.cast_zero] at hsub
      rw [← hsub]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_add_one, invHalf_add, zero_add]
    simp only [Function.comp_def, h]
    simpa using (tendsto_invHalf 0).const_sub (invHalf 0 0)
  have h2 : HasSum (fun n : ℕ ↦ invHalf 0 (-(n + 1 : ℤ)) - invHalf 1 (-(n + 1 : ℤ)))
      (-invHalf 0 0) := by
    have hinj : Function.Injective (fun n : ℕ ↦ -(n + 1 : ℤ)) := fun i j h ↦ by
      simpa using h
    refine ((hs.comp_injective hinj).hasSum_iff_tendsto_nat).2 ?_
    have h (N : ℕ) : ∑ i ∈ Finset.range N, (invHalf 0 (-(i + 1 : ℤ)) - invHalf 1 (-(i + 1 : ℤ))) =
        invHalf 0 (-(N : ℤ)) - invHalf 0 0 := by
      have hsub := Finset.sum_range_sub (fun i : ℕ ↦ invHalf 0 (-(i : ℤ))) N
      rw [Nat.cast_zero, neg_zero] at hsub
      rw [← hsub]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have : invHalf 1 (-(i + 1 : ℤ)) = invHalf 0 (-(i : ℤ)) := by
        rw [show (1 : ℤ) = 0 + 1 from rfl, ← invHalf_add]
        congr 1
        ring
      rw [this, Nat.cast_add_one]
    simp only [Function.comp_def, h]
    have ht : Tendsto (fun n : ℕ ↦ invHalf 0 (-(n : ℤ))) atTop (𝓝 0) := by
      have := (tendsto_invHalf (-1)).neg
      rw [neg_zero] at this
      exact this.congr fun n ↦ by rw [invHalf_neg, sub_zero]
    simpa using ht.sub_const (invHalf 0 0)
  have := HasSum.of_nat_of_neg_add_one (f := fun n ↦ invHalf 0 n - invHalf 1 n) h1 h2
  rwa [add_neg_cancel] at this

private lemma hasSum_invHalf_sub_succ (c : ℤ) :
    HasSum (fun n ↦ invHalf c n - invHalf (c + 1) n) 0 := by
  refine ((Equiv.addRight c).hasSum_iff.2 hasSum_invHalf_sub_succ_zero).congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.coe_addRight, invHalf_add, zero_add, add_comm 1 c]

private lemma hasSum_invHalf_sub (a b : ℤ) : HasSum (fun n ↦ invHalf a n - invHalf b n) 0 := by
  have key (a b : ℤ) (h : a ≤ b) : HasSum (fun n ↦ invHalf a n - invHalf b n) 0 := by
    obtain ⟨k, rfl⟩ := Int.le.dest h
    induction k with
    | zero => simp
    | succ k ih =>
      have := (ih (by omega)).add (hasSum_invHalf_sub_succ (a + k))
      rw [add_zero] at this
      refine this.congr_fun fun n ↦ ?_
      rw [Nat.cast_add_one, ← add_assoc]
      ring
  rcases le_total a b with h | h
  · exact key a b h
  · have := (key b a h).neg
    rw [neg_zero] at this
    exact this.congr_fun fun n ↦ by ring

private lemma hasSum_invHalf_mul_of_ne {a b : ℤ} (hab : a ≠ b) :
    HasSum (fun n ↦ invHalf a n * invHalf b n) 0 := by
  have h : (b : ℝ) - a ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab.symm)
  have := (hasSum_invHalf_sub a b).mul_left ((b : ℝ) - a)⁻¹
  rw [mul_zero] at this
  exact this.congr_fun fun n ↦ by rw [invHalf_sub_invHalf, inv_mul_cancel_left₀ h]

private lemma hasSum_prod_invHalf (S : Finset ℤ) (hS : 2 ≤ S.card) :
    HasSum (fun n ↦ ∏ x ∈ S, invHalf x n) 0 := by
  obtain ⟨k, h⟩ : ∃ k, S.card = k + 2 := ⟨S.card - 2, by omega⟩
  induction k generalizing S with
  | zero =>
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
    exact (hasSum_invHalf_mul_of_ne hab).congr_fun fun n ↦ Finset.prod_pair hab
  | succ k ih =>
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < S.card by omega)
    have hA := ih (S.erase a) (by rw [Finset.card_erase_of_mem ha]; omega)
      (by rw [Finset.card_erase_of_mem ha]; omega)
    have hB := ih (S.erase b) (by rw [Finset.card_erase_of_mem hb]; omega)
      (by rw [Finset.card_erase_of_mem hb]; omega)
    have h0 : (a : ℝ) - b ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
    have := (hA.sub hB).mul_left ((a : ℝ) - b)⁻¹
    rw [sub_zero, mul_zero] at this
    refine this.congr_fun fun n ↦ ?_
    have hb' : b ∈ S.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
    have ha' : a ∈ S.erase b := Finset.mem_erase.2 ⟨hab, ha⟩
    rw [← Finset.mul_prod_erase S (fun x ↦ invHalf x n) ha,
      ← Finset.mul_prod_erase (S.erase a) (fun x ↦ invHalf x n) hb',
      ← Finset.mul_prod_erase (S.erase b) (fun x ↦ invHalf x n) ha',
      Finset.erase_right_comm (a := b), ← sub_mul, invHalf_sub_invHalf b a n]
    field_simp

/-- `∑_{n ∈ ℤ} u_a(n) u_b(n)` is `π²` if `a = b` and `0` otherwise. -/
theorem hasSum_invHalf_mul_invHalf (a b : ℤ) :
    HasSum (fun n ↦ invHalf a n * invHalf b n) (if a = b then Real.pi ^ 2 else 0) := by
  split_ifs with h
  · subst h
    exact (hasSum_invHalf_sq a).congr_fun fun n ↦ (sq _).symm
  · exact hasSum_invHalf_mul_of_ne h

/-- **Lemma 3**, first part: the series of `C(a_1, …, a_r)` converges to `0` for distinct integers
`a_1, …, a_r`, `r ≥ 2`. -/
theorem hasSum_halfSum_of_injective {r : ℕ} (hr : 2 ≤ r) {a : Fin r → ℤ}
    (ha : Function.Injective a) :
    HasSum (fun n : ℤ ↦ ∏ i, 1 / ((n : ℝ) + a i + 1 / 2)) 0 := by
  have h := hasSum_prod_invHalf (Finset.univ.image a)
    (by rwa [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin])
  exact h.congr_fun fun n ↦ (Finset.prod_image (f := fun x ↦ invHalf x n) ha.injOn).symm

/-- **Lemma 3**: `C(a, a) = π²`. -/
theorem hasSum_halfSum_two (a : ℤ) :
    HasSum (fun n : ℤ ↦ ∏ i, 1 / ((n : ℝ) + (![a, a] i : ℤ) + 1 / 2)) (Real.pi ^ 2) := by
  refine (hasSum_invHalf_sq a).congr_fun fun n ↦ ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, invHalf, sq]

/-- **Lemma 3**: `C(a, b, b) = π² / (a - b)`, for `a ≠ b`. -/
theorem hasSum_halfSum_three {a b : ℤ} (hab : a ≠ b) :
    HasSum (fun n : ℤ ↦ ∏ i, 1 / ((n : ℝ) + (![a, b, b] i : ℤ) + 1 / 2))
      (Real.pi ^ 2 / ((a : ℝ) - b)) := by
  have h0 : (a : ℝ) - b ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
  have := ((hasSum_invHalf_sq b).sub (hasSum_invHalf_mul_of_ne hab)).mul_left ((a : ℝ) - b)⁻¹
  rw [sub_zero, inv_mul_eq_div] at this
  refine this.congr_fun fun n ↦ ?_
  change ∏ i, invHalf (![a, b, b] i) n = _
  simp only [Fin.prod_univ_three, Matrix.cons_val]
  have h := invHalf_sub_invHalf b a n
  field_simp
  linear_combination -(invHalf b n) * h

/-- **Lemma 3**: `C(a, a, b, b) = 2π² / (a - b)²`, for `a ≠ b`. -/
theorem hasSum_halfSum_four {a b : ℤ} (hab : a ≠ b) :
    HasSum (fun n : ℤ ↦ ∏ i, 1 / ((n : ℝ) + (![a, a, b, b] i : ℤ) + 1 / 2))
      (2 * Real.pi ^ 2 / ((a : ℝ) - b) ^ 2) := by
  have h0 : (a : ℝ) - b ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
  have := (((hasSum_invHalf_sq a).add (hasSum_invHalf_sq b)).sub
    ((hasSum_invHalf_mul_of_ne hab).mul_left 2)).mul_left (((a : ℝ) - b) ^ 2)⁻¹
  rw [mul_zero, sub_zero, ← two_mul, inv_mul_eq_div] at this
  refine this.congr_fun fun n ↦ ?_
  change ∏ i, invHalf (![a, a, b, b] i) n = _
  simp only [Fin.prod_univ_four, Matrix.cons_val]
  have h : invHalf b n - invHalf a n = ((a : ℝ) - b) * (invHalf a n * invHalf b n) := by
    rw [invHalf_sub_invHalf, mul_comm (invHalf b n)]
  have h2 : invHalf a n ^ 2 + invHalf b n ^ 2 - 2 * (invHalf a n * invHalf b n) =
      (((a : ℝ) - b) * (invHalf a n * invHalf b n)) ^ 2 := by
    rw [← h]
    ring
  rw [h2]
  field_simp

/-- **Lemma 3** in the notation of the paper. -/
theorem lemma3 :
    (∀ (r : ℕ) (a : Fin r → ℤ), 2 ≤ r → Function.Injective a → halfSum a = 0) ∧
    (∀ a : ℤ, halfSum ![a, a] = Real.pi ^ 2) ∧
    ∀ a b : ℤ, a ≠ b → halfSum ![a, b, b] = Real.pi ^ 2 / ((a : ℝ) - b) ∧
      halfSum ![a, a, b, b] = 2 * Real.pi ^ 2 / ((a : ℝ) - b) ^ 2 := by
  refine ⟨fun r a hr ha ↦ (hasSum_halfSum_of_injective hr ha).tsum_eq,
    fun a ↦ (hasSum_halfSum_two a).tsum_eq, fun a b hab ↦
    ⟨(hasSum_halfSum_three hab).tsum_eq, (hasSum_halfSum_four hab).tsum_eq⟩⟩

/-- `∑_{n ≥ 1} 1 / (n + 1/2)² = π²/2 - 4`. -/
theorem hasSum_inv_node_sq : HasSum (fun n ↦ 1 / node n ^ 2) (Real.pi ^ 2 / 2 - 4) := by
  have h := hasSum_invHalf_sq 0
  have hs : Summable (fun n : ℕ ↦ invHalf 0 n ^ 2) := h.summable.comp_injective Nat.cast_injective
  have hr (n : ℕ) : invHalf 0 (-(n + 1 : ℤ)) ^ 2 = invHalf 0 n ^ 2 := by
    rw [invHalf_neg, neg_sq, invHalf_add, show (-1 : ℤ) - 0 + 1 = 0 by ring]
  have h2 := h.nat_add_neg_add_one
  simp only [hr] at h2
  have h3 : HasSum (fun n : ℕ ↦ invHalf 0 n ^ 2) (Real.pi ^ 2 / 2) := by
    rw [h2.unique (hs.hasSum.add hs.hasSum), ← two_mul,
      mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    exact hs.hasSum
  have h4 := (hasSum_nat_add_iff' 1).2 h3
  have h5 : ∑ i ∈ Finset.range 1, invHalf 0 (i : ℤ) ^ 2 = 4 := by
    norm_num [invHalf]
  rw [h5] at h4
  refine h4.congr_fun fun n ↦ ?_
  simp [invHalf, node]

end HB
