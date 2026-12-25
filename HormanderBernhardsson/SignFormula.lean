/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderBernhardsson.Product
public import HormanderBernhardsson.PointEval.Basic
public import HormanderBernhardsson.PointEval.Variation
public import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# The integral of `(Φ - Ψ) f`

This is the first formula in the proof of Lemma 1 (Section 2 of the paper), for a general function
`f` in place of `φ₂(· - y)`: for `φ ∈ PW^1` of the form (5), with `t_n → ∞`, and `f` continuous,
`(‖φ‖₁ / 2) ∫ (Φ - Ψ) f` is `∫_{-1/2}^{1/2} f` plus the alternating series of the integrals of
`f(x) + f(-x)` between `t_n` and `n + 1/2` (`HasForm.integral_diffFun_mul`).

The proof: for real `x` the sign of `φ x` is `(-1)^M`, where `M` is the number of the `t_n` below
`|x|`; in the same way the sign of `cos πx` is given by the number of the half-integers below `|x|`.
So `(‖φ‖₁ / 2) (Φ - Ψ)` is, almost everywhere, a series of differences of indicator functions, which
is integrated term by term.

Module document: `blueprint/M07_SignFormula.md`.

## Implementation notes

The paper writes the factor in front of `∫ (Φ - Ψ) f` as `1 / (2 ‖φ‖₁)`; the correct factor is
`‖φ‖₁ / 2`. The function `Φ - Ψ` need not be in `L¹` or `L²`, hence the summability hypothesis on
`f`.
-/

public section

open Filter Topology PointEval MeasureTheory Set

namespace HB

/-- A strictly increasing sequence which tends to infinity is below `y` exactly on an initial
segment of the indices. -/
private lemma exists_count {s : ℕ → ℝ} (hs : StrictMono s) (ht : Tendsto s atTop atTop) (y : ℝ) :
    ∃ M : ℕ, ∀ n, s n < y ↔ n < M := by
  have h : IsLowerSet {n | s n < y} := fun a b hab ha ↦ (hs.monotone hab).trans_lt ha
  rcases h.eq_univ_or_Iio with h | ⟨M, hM⟩
  · obtain ⟨n, hn⟩ := (ht.eventually_ge_atTop y).exists
    exact absurd (h.symm ▸ mem_univ n : n ∈ {n | s n < y}) (not_lt.2 hn)
  · exact ⟨M, fun n ↦ Set.ext_iff.1 hM n⟩

/-- The telescoping sum `∑ (-1)^{n+1} 1_{s_n < y} = ((-1)^M - 1) / 2`. -/
private lemma hasSum_alternating {s : ℕ → ℝ} {y : ℝ} {M : ℕ} (hM : ∀ n, s n < y ↔ n < M) :
    HasSum (fun n ↦ (-1 : ℝ) ^ (n + 1) * if s n < y then 1 else 0) (((-1) ^ M - 1) / 2) := by
  have h : ∀ N : ℕ, ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) = ((-1) ^ N - 1) / 2 := by
    intro N
    simp only [pow_succ, ← Finset.sum_mul, geom_sum_eq (by norm_num : (-1 : ℝ) ≠ 1)]
    ring
  rw [← h M]
  have hz : ∀ n ∉ Finset.range M, ((-1 : ℝ) ^ (n + 1) * if s n < y then 1 else 0) = 0 := by
    intro n hn
    rw [ite_eq_right_of_eq_false, mul_zero]
    exact eq_false fun hs ↦ hn (Finset.mem_range.2 ((hM n).1 hs))
  have e : ∑ n ∈ Finset.range M, (-1 : ℝ) ^ (n + 1) =
      ∑ n ∈ Finset.range M, (-1 : ℝ) ^ (n + 1) * if s n < y then 1 else 0 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [ite_eq_left_of_eq_true, mul_one]
    exact eq_true ((hM n).2 (Finset.mem_range.1 hn))
  rw [e]
  exact hasSum_sum_of_ne_finset_zero hz

/-- The sign of the product (5) on the real line is `(-1)^M`, where `M` is the number of terms of
the sequence below `|x|`. -/
private lemma eq_neg_one_pow_mul_norm {φ : ℂ → ℂ} {t : ℕ → ℝ} (h : HasForm φ t) {x : ℝ} {M : ℕ}
    (hM : ∀ n, t n < |x| ↔ n < M) : φ x = (-1) ^ M * ‖φ x‖ := by
  set a : ℕ → ℝ := fun n ↦ 1 - x ^ 2 / t n ^ 2 with ha
  have hsq : ∀ n, a n = (t n ^ 2 - |x| ^ 2) / t n ^ 2 := fun n ↦ by
    have := (h.pos n).ne'
    rw [ha, sq_abs]
    field_simp
  have hneg : ∀ n < M, a n ≤ 0 := fun n hn ↦ by
    have h1 := (hM n).2 hn
    rw [hsq]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have := pow_le_pow_left₀ (h.pos n).le h1.le 2
    linarith
  have hpos : ∀ n, M ≤ n → 0 ≤ a n := fun n hn ↦ by
    have h1 : |x| ≤ t n := not_lt.1 fun h2 ↦ (not_lt.2 hn) ((hM n).1 h2)
    rw [hsq]
    refine div_nonneg ?_ (sq_nonneg _)
    have := pow_le_pow_left₀ (abs_nonneg x) h1 2
    linarith
  have hprod : ∀ m, 0 ≤ (-1 : ℝ) ^ min m M * ∏ n ∈ Finset.range m, a n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ]
      rcases lt_or_ge m M with hm | hm
      · rw [min_eq_left (Nat.succ_le_of_lt hm), pow_succ]
        rw [min_eq_left hm.le] at ih
        have e : (-1 : ℝ) ^ m * -1 * ((∏ n ∈ Finset.range m, a n) * a m) =
            ((-1) ^ m * ∏ n ∈ Finset.range m, a n) * -a m := by ring
        rw [e]
        exact mul_nonneg ih (neg_nonneg.2 (hneg m hm))
      · rw [min_eq_right (hm.trans (Nat.le_succ m)), ← mul_assoc]
        rw [min_eq_right hm] at ih
        exact mul_nonneg ih (hpos m hm)
  have hlim : Tendsto (fun m ↦ ((∏ n ∈ Finset.range m, a n : ℝ) : ℂ)) atTop (𝓝 (φ x)) := by
    refine (h.2.2 x).tendsto_prod_nat.congr fun m ↦ ?_
    simp only [ha, Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_pow]
  obtain ⟨r, hr⟩ := h.exists_ofReal x
  have hre : Tendsto (fun m ↦ ∏ n ∈ Finset.range m, a n) atTop (𝓝 r) :=
    Filter.tendsto_ofReal_iff.1 (hr ▸ hlim)
  have hsign : 0 ≤ (-1 : ℝ) ^ M * r := by
    refine ge_of_tendsto (hre.const_mul _) ?_
    filter_upwards [eventually_ge_atTop M] with m hm
    simpa only [min_eq_right hm] using hprod m
  have hn : ‖φ x‖ = (-1 : ℝ) ^ M * r := by
    rw [hr, Complex.norm_real, Real.norm_eq_abs, ← abs_of_nonneg hsign, abs_mul, abs_neg_one_pow,
      one_mul]
  have h1 : ((-1 : ℂ) ^ M) * (-1) ^ M = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hn]
  push_cast
  rw [← mul_assoc, h1, one_mul]
  exact hr

/-- The sign of `cos πx` is `-(-1)^M`, up to the term of `|x| < 1/2`. -/
private lemma neg_sign_cos {x : ℝ} {M : ℕ} (hM : ∀ n, node n < |x| ↔ n < M) (h1 : |x| ≠ 1 / 2)
    (h2 : ∀ n, |x| ≠ node n) :
    -(SignType.sign (Real.cos (Real.pi * x)) : ℝ) =
      (-1) ^ M - 2 * (if |x| < 1 / 2 then 1 else 0) := by
  have hc : Real.cos (Real.pi * x) = Real.cos (Real.pi * |x|) := by
    rcases abs_choice x with h | h <;> rw [h]
    rw [mul_neg, Real.cos_neg]
  rw [hc]
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne h1 with h | h
  · have hM0 : M = 0 := by
      by_contra h0
      have := (hM 0).2 (Nat.pos_of_ne_zero h0)
      norm_num [node] at this
      linarith
    have hcos : 0 < Real.cos (Real.pi * |x|) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have := mul_nonneg hpi.le (abs_nonneg x)
        linarith
      · nlinarith
    rw [sign_pos hcos, hM0, ite_eq_left h]
    norm_num
  · set u : ℝ := |x| - (M + 1) with hu
    have hu1 : u < 1 / 2 := by
      have h3 : ¬ node M < |x| := fun h4 ↦ lt_irrefl M ((hM M).1 h4)
      have h4 := lt_of_le_of_ne (not_lt.1 h3) (h2 M)
      rw [node] at h4
      linarith
    have hu2 : -(1 / 2) < u := by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · rw [hu, h0, Nat.cast_zero]
        linarith
      · have h3 := (hM (M - 1)).2 (Nat.sub_lt h0 one_pos)
        rw [node, Nat.cast_pred h0] at h3
        linarith
    have hcos : 0 < Real.cos (Real.pi * u) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    have e : Real.pi * |x| = Real.pi * u + (M + 1 : ℕ) * Real.pi := by
      rw [hu]
      push_cast
      ring
    rw [e, Real.cos_add_nat_mul_pi, ite_eq_right (not_lt.2 h.le), mul_zero, sub_zero]
    rcases neg_one_pow_eq_or ℝ M with h3 | h3
    · rw [pow_succ, h3, one_mul, neg_one_mul, Left.sign_neg, sign_pos hcos]
      norm_num
    · rw [pow_succ, h3, neg_one_mul, neg_neg, one_mul, sign_pos hcos]
      norm_num

/-- The integral of `g` over the set of the `x` with `|x|` between `a` and `b`. -/
private lemma setIntegral_abs_uIoc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {g : ℝ → E} (hg : Continuous g) :
    IntegrableOn g {x | |x| ∈ uIoc a b} ∧
      ∫ x in {x | |x| ∈ uIoc a b}, g x = ∫ x in uIoc a b, (g x + g (-x)) := by
  set c := min a b with hc
  set d := max a b with hd
  have hc0 : 0 < c := lt_min ha hb
  have hS : {x : ℝ | |x| ∈ uIoc a b} = Ioc c d ∪ Ico (-d) (-c) := by
    ext x
    simp only [mem_ofPred_eq, uIoc, ← hc, ← hd, mem_union, mem_Ioc, mem_Ico]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      refine ⟨Or.inl, fun h ↦ h.elim id fun h ↦ absurd h.2 ?_⟩
      linarith
    · rw [abs_of_nonpos hx]
      refine ⟨fun h ↦ Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩, fun h ↦ h.elim ?_ ?_⟩
      · intro h
        exact absurd h.1 (by linarith)
      · intro h
        exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hdis : Disjoint (Ioc c d) (Ico (-d) (-c)) := by
    refine Set.disjoint_left.2 fun x h1 h2 ↦ ?_
    linarith [h1.1, h2.2]
  have hi1 : IntegrableOn g (Ioc c d) := hg.integrableOn_Ioc
  have hi2 : IntegrableOn g (Ico (-d) (-c)) :=
    (hg.integrableOn_Icc (a := -d) (b := -c)).mono_set Ico_subset_Icc_self
  have hi3 : IntegrableOn (fun x ↦ g (-x)) (Ioc c d) := (hg.comp continuous_neg).integrableOn_Ioc
  refine ⟨hS ▸ hi1.union hi2, ?_⟩
  have e : ∫ x in Ico (-d) (-c), g x = ∫ x in Ioc c d, g (-x) := by
    have hcd : c ≤ d := min_le_max
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_neg hcd),
      ← intervalIntegral.integral_of_le hcd, intervalIntegral.integral_comp_neg]
  rw [hS, setIntegral_union hdis measurableSet_Ico hi1 hi2, e, ← integral_add hi1 hi3]
  rfl

/-- The function `1_{a < |x|} - 1_{b < |x|}` is `±1` on the set of the `x` with `|x|` between `a`
and `b`, and `0` outside. -/
private lemma ite_sub_ite_eq (a b y : ℝ) :
    (if a < y then (1 : ℝ) else 0) - (if b < y then 1 else 0) =
      (if a ≤ b then 1 else -1) * (uIoc a b).indicator 1 y := by
  rcases le_total a b with h | h
  · rw [ite_eq_left h, one_mul, uIoc_of_le h]
    by_cases h1 : a < y
    · by_cases h2 : b < y
      · rw [ite_eq_left h1, ite_eq_left h2, sub_self, indicator_of_notMem]
        exact fun h3 ↦ absurd h3.2 (not_le.2 h2)
      · rw [ite_eq_left h1, ite_eq_right h2, sub_zero,
          indicator_of_mem (show y ∈ Ioc a b from ⟨h1, not_lt.1 h2⟩),
          Pi.one_apply]
    · rw [ite_eq_right h1, ite_eq_right fun h2 ↦ h1 (h.trans_lt h2), sub_self, indicator_of_notMem]
      exact fun h3 ↦ h1 h3.1
  · rw [uIoc_of_ge h]
    by_cases h1 : b < y
    · by_cases h2 : a < y
      · rw [ite_eq_left h1, ite_eq_left h2, sub_self, indicator_of_notMem,
        mul_zero]
        exact fun h3 ↦ absurd h3.2 (not_le.2 h2)
      · rw [ite_eq_left h1, ite_eq_right h2, zero_sub,
          indicator_of_mem (show y ∈ Ioc b a from ⟨h1, not_lt.1 h2⟩),
          Pi.one_apply, mul_one]
        split_ifs with h3
        · exact absurd (h1.trans_le (not_lt.1 h2)) (not_lt.2 h3)
        · rfl
    · rw [ite_eq_right h1, ite_eq_right fun h2 ↦ h1 (h.trans_lt h2), sub_self, indicator_of_notMem,
        mul_zero]
      exact fun h3 ↦ h1 h3.1

/-- Almost everywhere, `(‖φ‖₁ / 2) (Φ - Ψ) - 1_{|x| < 1/2}` is the alternating series of the
differences of the indicator functions of `t_n < |x|` and of `n + 1/2 < |x|`. -/
private lemma HasForm.ae_hasSum_ite_sub_ite {φ : ℂ → ℂ} {t : ℕ → ℝ} (h : HasForm φ t)
    (hφ : Differentiable ℂ φ) (hN : (normPow 1 φ : ℂ) ≠ 0) (ht : Tendsto t atTop atTop) :
    ∀ᵐ x : ℝ, HasSum (fun n ↦ (-1 : ℂ) ^ (n + 1) *
        (((if t n < |x| then 1 else 0) - (if node n < |x| then 1 else 0) : ℝ) : ℂ))
      ((normPow 1 φ : ℂ) / 2 * diffFun φ x - (((if |x| < 1 / 2 then 1 else 0) : ℝ) : ℂ)) := by
  have h0 : φ 0 ≠ 0 := by
    rw [h.apply_zero]
    exact one_ne_zero
  have hcount : (({1 / 2, -(1 / 2)} : Set ℝ) ∪ range node ∪ range fun n ↦ -node n).Countable :=
    (((toFinite _).countable).union (countable_range _)).union (countable_range _)
  filter_upwards [PointEval.ae_apply_ne_zero hφ h0, hcount.ae_notMem volume] with x hx hx'
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_range, not_or,
    not_exists] at hx'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hx'
  have habs : |x| ≠ 1 / 2 := fun e ↦ by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 e with e | e
    · exact h1 e
    · exact h2 e
  have habs' : ∀ n, |x| ≠ node n := fun n e ↦ by
    rcases (abs_eq (node_pos n).le).1 e with e | e
    · exact h3 n e.symm
    · exact h4 n e.symm
  obtain ⟨M, hM⟩ := exists_count h.2.1 ht |x|
  obtain ⟨L, hL⟩ := exists_count strictMono_node tendsto_node_atTop |x|
  have hsum := Complex.hasSum_ofReal.2 ((hasSum_alternating hM).sub (hasSum_alternating hL))
  have hΦ : dualFun 1 φ x = (((-1) ^ M / normPow 1 φ : ℝ) : ℂ) := by
    have e := eq_neg_one_pow_mul_norm h hM
    have hn : (‖φ x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
    have h12 : (1 : ℝ) - 2 = -1 := by norm_num
    rw [dualFun, h12, Real.rpow_neg_one]
    generalize ‖φ x‖ = r at e hn ⊢
    rw [e]
    push_cast
    field_simp
  have hΨ : squareFun φ x =
      ((((-1) ^ L - 2 * (if |x| < 1 / 2 then 1 else 0)) / normPow 1 φ : ℝ) : ℂ) := by
    rw [squareFun, neg_sign_cos hL habs habs']
  have hval : (normPow 1 φ : ℂ) / 2 * diffFun φ x - (((if |x| < 1 / 2 then 1 else 0) : ℝ) : ℂ) =
      ((((-1 : ℝ) ^ M - 1) / 2 - ((-1) ^ L - 1) / 2 : ℝ) : ℂ) := by
    rw [diffFun, hΦ, hΨ]
    push_cast
    field_simp
    ring
  rw [hval]
  refine hsum.congr_fun fun n ↦ ?_
  push_cast
  ring

/-- Integration against the difference of the indicator functions of `a < |x|` and `b < |x|`,
`a, b > 0`. -/
private lemma integral_ite_sub_ite_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℂ}
    (hf : Continuous f) :
    let g : ℝ → ℂ := fun x ↦
      (((if a < |x| then 1 else 0) - (if b < |x| then 1 else 0) : ℝ) : ℂ) * f x
    Integrable g ∧ ∫ x, g x = ∫ x in a..b, (f x + f (-x)) ∧
      ∫ x, ‖g x‖ = ∫ x in uIoc a b, (‖f x‖ + ‖f (-x)‖) := by
  intro g
  set S : Set ℝ := {x | |x| ∈ uIoc a b}
  have hSm : MeasurableSet S := measurableSet_uIoc.preimage continuous_abs.measurable
  set ε : ℂ := if a ≤ b then 1 else -1 with hε
  have hε1 : ‖ε‖ = 1 := by
    rw [hε]
    split_ifs <;> simp
  have hg : g = fun x ↦ ε * S.indicator f x := by
    funext x
    have e : S.indicator f x = (((uIoc a b).indicator (1 : ℝ → ℝ) |x| : ℝ) : ℂ) * f x := by
      by_cases hx : |x| ∈ uIoc a b
      · rw [indicator_of_mem (show x ∈ S from hx), indicator_of_mem hx, Pi.one_apply,
          Complex.ofReal_one, one_mul]
      · rw [indicator_of_notMem (show x ∉ S from hx), indicator_of_notMem hx,
          Complex.ofReal_zero, zero_mul]
    simp only [g, ite_sub_ite_eq, e, hε]
    split_ifs <;> push_cast <;> ring
  rw [hg]
  refine ⟨((integrable_indicator_iff hSm).2 (setIntegral_abs_uIoc ha hb hf).1).const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, integral_indicator hSm, (setIntegral_abs_uIoc ha hb hf).2,
      intervalIntegral.intervalIntegral_eq_integral_uIoc, hε]
    split_ifs
    · rw [one_smul, one_mul]
    · rw [neg_one_smul, neg_one_mul]
  · simp only [norm_mul, hε1, one_mul, norm_indicator_eq_indicator_norm]
    rw [integral_indicator hSm]
    exact (setIntegral_abs_uIoc ha hb hf.norm).2

/-- The norm of a function of `PW^1` of the form (5) is positive. -/
theorem HasForm.normPow_pos {φ : ℂ → ℂ} {t : ℕ → ℝ} (h : HasForm φ t) (hφ : φ ∈ PW 1) :
    0 < normPow 1 φ :=
  PointEval.normPow_pos one_pos hφ (by rw [h.apply_zero]; exact one_ne_zero)

/-- For `f` continuous on `ℝ` with `∑ ∫_{I_n} (|f(x)| + |f(-x)|) dx < ∞`, where `I_n` is the
interval between `t_n` and `n + 1/2`, `(‖φ‖₁ / 2) ∫ (Φ - Ψ) f = ∫_{-1/2}^{1/2} f + ∑_{n ≥ 1} (-1)^n
∫_{t_n}^{n + 1/2} (f(x) + f(-x)) dx`. -/
theorem HasForm.integral_diffFun_mul {φ : ℂ → ℂ} {t : ℕ → ℝ} (h : HasForm φ t) (hφ : φ ∈ PW 1)
    (ht : Tendsto t atTop atTop) {f : ℝ → ℂ} (hf : Continuous f)
    (hs : Summable fun n ↦ ∫ x in uIoc (t n) (node n), (‖f x‖ + ‖f (-x)‖)) :
    Integrable (fun x ↦ diffFun φ x * f x) ∧
      HasSum (fun n ↦ (-1 : ℂ) ^ (n + 1) * ∫ x in t n..node n, (f x + f (-x)))
        ((normPow 1 φ : ℂ) / 2 * (∫ x, diffFun φ x * f x) -
          ∫ x in (-(1 / 2) : ℝ)..(1 / 2), f x) := by
  have hN : (normPow 1 φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.normPow_pos hφ).ne'
  set G : ℕ → ℝ → ℂ := fun n x ↦ (-1 : ℂ) ^ (n + 1) *
    ((((if t n < |x| then 1 else 0) - (if node n < |x| then 1 else 0) : ℝ) : ℂ) * f x) with hG
  have hterm := fun n ↦ integral_ite_sub_ite_mul (h.pos n) (node_pos n) hf
  have hGint : ∀ n, Integrable (G n) := fun n ↦ (hterm n).1.const_mul _
  have hGval : ∀ n, ∫ x, G n x = (-1 : ℂ) ^ (n + 1) * ∫ x in t n..node n, (f x + f (-x)) :=
    fun n ↦ by rw [integral_const_mul, (hterm n).2.1]
  have hGsum : Summable fun n ↦ ∫ x, ‖G n x‖ := by
    refine hs.congr fun n ↦ ?_
    rw [← (hterm n).2.2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hG, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  -- the pointwise identity
  set I : Set ℝ := {x | |x| < 1 / 2} with hI
  have hIm : MeasurableSet I := measurableSet_lt continuous_abs.measurable measurable_const
  set g : ℝ → ℂ := fun x ↦ (normPow 1 φ : ℂ) / 2 * (diffFun φ x * f x) - I.indicator f x with hg
  have hae : ∀ᵐ x : ℝ, HasSum (fun n ↦ G n x) (g x) := by
    filter_upwards [h.ae_hasSum_ite_sub_ite hφ.1 hN ht] with x hx
    have hind : I.indicator f x = (((if |x| < 1 / 2 then 1 else 0) : ℝ) : ℂ) * f x := by
      by_cases hx : |x| < 1 / 2
      · rw [indicator_of_mem (show x ∈ I from hx), ite_eq_left hx, Complex.ofReal_one, one_mul]
      · rw [indicator_of_notMem (show x ∉ I from hx), ite_eq_right hx, Complex.ofReal_zero,
          zero_mul]
    have e : g x = ((normPow 1 φ : ℂ) / 2 * diffFun φ x -
        (((if |x| < 1 / 2 then 1 else 0) : ℝ) : ℂ)) * f x := by
      simp only [hg, hind]
      ring
    rw [e]
    refine (hx.mul_right (f x)).congr_fun fun n ↦ ?_
    simp only [hG, mul_assoc]
  have hgint : Integrable g :=
    TauCeti.integrable_of_hasSum_of_summable_integral_norm hGint hGsum hae
  have hIint : Integrable (I.indicator f) := by
    refine (integrable_indicator_iff hIm).2 ?_
    refine (hf.integrableOn_Icc (a := -(1 / 2)) (b := 1 / 2)).mono_set fun x hx ↦ ?_
    exact abs_le.1 (le_of_lt hx)
  have hprod : Integrable fun x ↦ diffFun φ x * f x := by
    refine ((hgint.add hIint).const_mul (2 / (normPow 1 φ : ℂ))).congr (.of_forall fun x ↦ ?_)
    simp only [hg, Pi.add_apply, sub_add_cancel]
    field_simp
  refine ⟨hprod, ?_⟩
  have hsum := hasSum_integral_of_summable_integral_norm hGint hGsum
  simp only [hGval] at hsum
  have e : ∫ x, ∑' n, G n x = (normPow 1 φ : ℂ) / 2 * (∫ x, diffFun φ x * f x) -
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2), f x := by
    have hI' : ∫ x, I.indicator f x = ∫ x in (-(1 / 2) : ℝ)..(1 / 2), f x := by
      have hIoo : I = Ioo (-(1 / 2)) (1 / 2) := by
        ext x
        simp only [hI, mem_ofPred_eq, mem_Ioo, abs_lt]
      rw [integral_indicator hIm, hIoo, intervalIntegral.integral_of_le (by norm_num),
        integral_Ioc_eq_integral_Ioo]
    have : ∀ᵐ x : ℝ, ∑' n, G n x = g x := hae.mono fun x hx ↦ hx.tsum_eq
    rw [integral_congr_ae this]
    simp only [hg]
    rw [integral_sub (hprod.const_mul _) hIint, integral_const_mul, hI']
  rwa [e] at hsum

end HB
