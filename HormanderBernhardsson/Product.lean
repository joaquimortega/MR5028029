/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderBernhardsson.Defs
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.EulerCosineProd
public import TauCeti.Analysis.Normed.Lp.L2Norm
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The product with zeros close to `±(n + 1/2)` is in `PW^1`

This is not in the paper, which assumes it: at the end of Section 2, Lemma 1 is applied to the
product `∏ (1 - x²/t_n²)`, `t_n = n + 1/2 - δ_n`, and it needs that this product is in `PW^1`.

Module document: `blueprint/M06_Product.md`. The bound on the real line compares the product with
`cos (π x) / (1 - 4 x²) = ∏ (1 - x² / (n + 1/2)²)`, `n ≥ 1`: for the integer `m` with
`|x - (m + 1/2)| ≤ 1/2`, the factor of index `m` (if `m ≥ 1`) is estimated together with the cosine,
and the other ones by the exponential of a sum which is bounded independently of `x`.

The file also has the elementary facts on the nodes `n + 1/2` and on the functions of the form (5)
of the paper (`HasForm`) which the later modules use.
-/

public section

open Filter MeasureTheory Topology PointEval

namespace HB

/-- The nodes `n + 1/2` are at least `3/2`. -/
private lemma three_halves_le_node (n : ℕ) : 3 / 2 ≤ node n := by
  unfold node
  linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]

/-- The nodes `n + 1/2` are positive. -/
theorem node_pos (n : ℕ) : 0 < node n := by linarith [three_halves_le_node n]

/-- The nodes `n + 1/2` increase strictly. -/
theorem strictMono_node : StrictMono node := fun m n h ↦ by
  unfold node
  gcongr

/-- The nodes `n + 1/2` tend to infinity. -/
theorem tendsto_node_atTop : Tendsto node atTop atTop :=
  tendsto_atTop_add_const_right _ _
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- A function of the form (5) is `1` at the origin. -/
theorem HasForm.apply_zero {φ : ℂ → ℂ} {t : ℕ → ℝ} (h : HasForm φ t) : φ 0 = 1 :=
  (h.2.2 0).unique (by simp)

/-- The terms of the sequence of a function of the form (5) are positive. -/
theorem HasForm.pos {φ : ℂ → ℂ} {t : ℕ → ℝ} (h : HasForm φ t) (n : ℕ) : 0 < t n :=
  h.1.trans_le (h.2.1.monotone n.zero_le)

/-- A function of the form (5) is real on the real line. -/
theorem HasForm.exists_ofReal {φ : ℂ → ℂ} {t : ℕ → ℝ} (h : HasForm φ t) (x : ℝ) :
    ∃ r : ℝ, φ x = r := by
  have h1 := (h.2.2 x).map (starRingEnd ℂ) Complex.continuous_conj
  have e : (starRingEnd ℂ ∘ fun n ↦ 1 - (x : ℂ) ^ 2 / (t n : ℂ) ^ 2) =
      fun n ↦ 1 - (x : ℂ) ^ 2 / (t n : ℂ) ^ 2 := by
    funext n
    simp only [Function.comp_apply, map_sub, map_one, map_div₀, map_pow, Complex.conj_ofReal]
  rw [e] at h1
  exact Complex.conj_eq_iff_real.1 (h1.unique (h.2.2 x))

/-- If `t_n - n - 1/2` is square summable, then `t_n → ∞`. -/
theorem tendsto_atTop_of_memℓp {t : ℕ → ℝ} (h : Memℓp (fun n ↦ t n - node n) 2) :
    Tendsto t atTop atTop := by
  have hs := TauCeti.memℓp_two_iff_summable_sq.1 h
  set D := ∑' n, (t n - node n) ^ 2
  refine tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ) + -D) (fun n ↦ ?_)
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h1 : (t n - node n) ^ 2 ≤ D := hs.le_tsum n fun _ _ ↦ sq_nonneg _
  have h2 : -(t n - node n) ≤ 1 + (t n - node n) ^ 2 := by
    nlinarith [sq_nonneg (t n - node n + 1 / 2)]
  unfold node at h1 h2
  linarith

private lemma le_node_sub {δ : ℕ → ℝ} (hb : ∀ n, |δ n| ≤ 1 / 4) (n : ℕ) :
    (n : ℝ) + 5 / 4 ≤ node n - δ n := by
  have := (abs_le.1 (hb n)).2
  unfold node
  linarith

private lemma node_sub_pos {δ : ℕ → ℝ} (hb : ∀ n, |δ n| ≤ 1 / 4) (n : ℕ) : 0 < node n - δ n := by
  have := le_node_sub hb n
  linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]

private lemma norm_factor_le {δ : ℕ → ℝ} (hb : ∀ n, |δ n| ≤ 1 / 4) (z : ℂ) (n : ℕ) :
    ‖z ^ 2 / ((node n - δ n : ℝ) : ℂ) ^ 2‖ ≤ ‖z‖ ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹ := by
  have h1 : (n : ℝ) + 1 ≤ node n - δ n := by linarith [le_node_sub hb n]
  rw [norm_div, norm_pow, norm_pow, Complex.norm_of_nonneg (node_sub_pos hb n).le,
    ← div_eq_mul_inv]
  gcongr

private lemma summable_inv_succ_sq : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ := by
  simpa only [one_div] using (Real.summable_one_div_nat_add_pow_iff 1).2 one_lt_two

private lemma hasProdLocallyUniformly_zeroProd {δ : ℕ → ℝ} (hb : ∀ n, |δ n| ≤ 1 / 4) :
    HasProdLocallyUniformly (fun (n : ℕ) (z : ℂ) ↦ 1 - z ^ 2 / ((node n - δ n : ℝ) : ℂ) ^ 2)
      (zeroProd fun n ↦ node n - δ n) := by
  refine hasProdLocallyUniformly_of_forall_compact fun K hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ z ∈ K,
      ‖-(z ^ 2 / ((node n - δ n : ℝ) : ℂ) ^ 2)‖ ≤ R ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹ := by
    refine Eventually.of_forall fun n z hz ↦ ?_
    rw [norm_neg]
    refine (norm_factor_le hb z n).trans ?_
    gcongr
    exact hR z hz
  have h := Summable.hasProdUniformlyOn_nat_one_add
    (f := fun n z ↦ -(z ^ 2 / ((node n - δ n : ℝ) : ℂ) ^ 2)) hK
    (summable_inv_succ_sq.mul_left (R ^ 2)) hbound fun n ↦ by fun_prop
  simp only [← sub_eq_add_neg] at h
  exact h

private lemma differentiable_zeroProd {δ : ℕ → ℝ} (hb : ∀ n, |δ n| ≤ 1 / 4) :
    Differentiable ℂ (zeroProd fun n ↦ node n - δ n) := by
  have h := (hasProdLocallyUniformly_zeroProd hb).hasProdLocallyUniformlyOn (s := Set.univ)
  rw [← differentiableOn_univ]
  exact h.differentiableOn (Eventually.of_forall fun s ↦ by
    simp only
    fun_prop) isOpen_univ

private lemma norm_zeroProd_le_exp {δ : ℕ → ℝ} (hb : ∀ n, |δ n| ≤ 1 / 4) (z : ℂ) :
    ‖zeroProd (fun n ↦ node n - δ n) z‖ ≤ Real.exp (Real.pi * ‖z‖) := by
  set r := ‖z‖ with hr
  have h1 := ((hasProdLocallyUniformly_zeroProd hb).hasProd (x := z)).tendsto_prod_nat.norm
  have h2 := (Complex.tendsto_euler_cos_prod (Complex.I * r)).norm
  have h3 : ‖Complex.cos (Real.pi * (Complex.I * r))‖ ≤ Real.exp (Real.pi * r) := by
    refine (Complex.norm_cos_le_exp_abs_im _).trans_eq ?_
    rw [Complex.im_ofReal_mul, Complex.I_mul_im, Complex.ofReal_re,
      abs_of_nonneg (mul_nonneg Real.pi_pos.le (norm_nonneg z))]
  refine (le_of_tendsto_of_tendsto' h1 h2 fun N ↦ ?_).trans h3
  rw [norm_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun n _ ↦ ?_
  have e : (1 : ℂ) - 4 * (Complex.I * r) ^ 2 / (2 * (n : ℂ) + 1) ^ 2 =
      ((1 + 4 * r ^ 2 / (2 * (n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [e, Complex.norm_of_nonneg (by positivity)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_of_nonneg (node_sub_pos hb n).le, ← hr]
  have h4 : (2 * (n : ℝ) + 1) / 2 ≤ node n - δ n := by linarith [le_node_sub hb n]
  have h5 : 4 * r ^ 2 / (2 * (n : ℝ) + 1) ^ 2 = r ^ 2 / ((2 * (n : ℝ) + 1) / 2) ^ 2 := by
    field_simp
    ring
  rw [h5]
  gcongr

/-- For `t_n = n + 1/2 - δ_n` with `δ ∈ ℓ²` and `|δ_n| ≤ 1/4`, the product (5) converges, `0 < t_1 <
t_2 < ⋯`, and the zeros of the product are the points `±t_n`. -/
theorem hasForm_zeroProd {δ : ℕ → ℝ} (hδ : Memℓp δ 2) (hb : ∀ n, |δ n| ≤ 1 / 4) :
    HasForm (zeroProd fun n ↦ node n - δ n) (fun n ↦ node n - δ n) ∧
      IsZeroSeq (zeroProd fun n ↦ node n - δ n) (fun n ↦ node n - δ n) := by
  have hmono : StrictMono fun n ↦ node n - δ n := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have h1 := (abs_le.1 (hb n)).1
    have h2 := (abs_le.1 (hb (n + 1))).2
    simp only [node]
    push_cast
    linarith
  have hprod : ∀ z : ℂ, HasProd (fun n ↦ 1 - z ^ 2 / ((node n - δ n : ℝ) : ℂ) ^ 2)
      (zeroProd (fun n ↦ node n - δ n) z) := fun z ↦
    (hasProdLocallyUniformly_zeroProd hb).hasProd
  have hlim : Tendsto (fun n ↦ node n - δ n) atTop atTop :=
    tendsto_atTop_of_memℓp (by
      have e : (fun n ↦ node n - δ n - node n) = -δ := by
        funext n
        simp
      rw [e]
      exact hδ.neg)
  have hfac : ∀ (z : ℂ) (n : ℕ), 1 - z ^ 2 / ((node n - δ n : ℝ) : ℂ) ^ 2 = 0 ↔
      z = ((node n - δ n : ℝ) : ℂ) ∨ z = -((node n - δ n : ℝ) : ℂ) := fun z n ↦ by
    have h0 : ((node n - δ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (node_sub_pos hb n).ne'
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq (pow_ne_zero 2 h0), sq_eq_sq_iff_eq_or_eq_neg]
  refine ⟨⟨node_sub_pos hb 0, hmono, hprod⟩, hmono, node_sub_pos hb 0, hlim, fun z ↦ ?_⟩
  constructor
  · intro hz
    by_contra hc
    rw [not_exists] at hc
    have hs : Summable fun n ↦ ‖-(z ^ 2 / ((node n - δ n : ℝ) : ℂ) ^ 2)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (summable_inv_succ_sq.mul_left (‖z‖ ^ 2))
      rw [norm_neg]
      exact norm_factor_le hb z n
    refine tprod_one_add_ne_zero_of_summable
      (f := fun n ↦ -(z ^ 2 / ((node n - δ n : ℝ) : ℂ) ^ 2)) (fun n ↦ ?_) hs ?_
    · rw [← sub_eq_add_neg]
      exact fun h ↦ hc n ((hfac z n).1 h)
    · simp only [← sub_eq_add_neg]
      exact hz
  · rintro ⟨n, hn⟩
    exact (hprod z).unique (hasProd_zero_of_exists_eq_zero ⟨n, (hfac z n).2 hn⟩)

/-- The factor `λ² / t²` of the comparison with the cosine product. -/
private lemma sq_node_div_le {δ : ℕ → ℝ} (hb : ∀ n, |δ n| ≤ 1 / 4) (n : ℕ) :
    node n ^ 2 / (node n - δ n) ^ 2 ≤ Real.exp (δ n ^ 2 + 1 / ((n : ℝ) + 1) ^ 2) := by
  have ht := node_sub_pos hb n
  have hn : (n : ℝ) + 1 ≤ node n - δ n := by linarith [le_node_sub hb n]
  have hl : 0 ≤ node n := (node_pos n).le
  have h1 : node n / (node n - δ n) ≤ Real.exp (|δ n| / (node n - δ n)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_add_one ht.ne']
    gcongr
    linarith [le_abs_self (δ n)]
  have h2 : 2 * (|δ n| / (node n - δ n)) ≤ δ n ^ 2 + 1 / ((n : ℝ) + 1) ^ 2 := by
    have h3 := two_mul_le_add_sq |δ n| (1 / (node n - δ n))
    have h4 : (1 / (node n - δ n)) ^ 2 ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
      rw [div_pow, one_pow]
      gcongr
    rw [sq_abs, mul_assoc, mul_one_div] at h3
    linarith
  calc node n ^ 2 / (node n - δ n) ^ 2 = (node n / (node n - δ n)) ^ 2 := (div_pow _ _ _).symm
    _ ≤ Real.exp (|δ n| / (node n - δ n)) ^ 2 := by
      gcongr
    _ = Real.exp (2 * (|δ n| / (node n - δ n))) := by
      rw [← Real.exp_natCast_mul]
      norm_num
    _ ≤ _ := Real.exp_le_exp.2 h2

/-- The factor `(t² - x²) / (λ² - x²)` of the comparison with the cosine product. -/
private lemma abs_ratio_le {δ : ℕ → ℝ} (hb : ∀ n, |δ n| ≤ 1 / 4) {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (hne : x ≠ node n) :
    |((node n - δ n) ^ 2 - x ^ 2) / (node n ^ 2 - x ^ 2)| ≤ 1 + 3 * |δ n| / |node n - x| := by
  have hl := three_halves_le_node n
  have h1 : 0 < |node n - x| := abs_pos.2 (sub_ne_zero.2 hne.symm)
  have h2 : 0 < node n + x := by linarith
  have h3 : node n ^ 2 - x ^ 2 = (node n - x) * (node n + x) := by ring
  have h4 : node n ^ 2 - x ^ 2 ≠ 0 := by
    rw [h3]
    exact mul_ne_zero (sub_ne_zero.2 hne.symm) h2.ne'
  have e : ((node n - δ n) ^ 2 - x ^ 2) / (node n ^ 2 - x ^ 2) =
      1 + -(δ n * (2 * node n - δ n)) / (node n ^ 2 - x ^ 2) := by
    rw [one_add_div h4]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_one, abs_div, abs_neg, abs_mul, h3, abs_mul, abs_of_pos h2]
  gcongr 1 + ?_
  have h5 := abs_le.1 (hb n)
  have h6 : |2 * node n - δ n| ≤ 3 * (node n + x) := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [div_le_div_iff₀ (mul_pos h1 h2) h1]
  calc |δ n| * |2 * node n - δ n| * |node n - x|
      ≤ |δ n| * (3 * (node n + x)) * |node n - x| := by gcongr
    _ = 3 * |δ n| * (|node n - x| * (node n + x)) := by ring

/-- The sum of `1 / (n - m)²` over a finite set of indices is bounded independently of `m`. -/
private lemma sum_inv_sq_le (s : Finset ℕ) (m : ℤ) :
    ∑ n ∈ s, 1 / ((n : ℝ) - m) ^ 2 ≤ ∑' k : ℤ, 1 / (k : ℝ) ^ 2 := by
  have h := (Real.summable_one_div_int_pow.mpr one_lt_two).sum_le_tsum
    (s.map ⟨fun n : ℕ ↦ (n : ℤ) - m, fun a b hab ↦ by simpa using hab⟩)
    (fun _ _ ↦ by positivity)
  rw [Finset.sum_map] at h
  change ∑ n ∈ s, 1 / ((((n : ℤ) - m : ℤ)) : ℝ) ^ 2 ≤ _ at h
  simpa only [Int.cast_sub, Int.cast_natCast] using h

/-- The product of the factors different from the one nearest to `x`. -/
private lemma prod_abs_ratio_le {δ : ℕ → ℝ} (hδ : Summable fun n ↦ δ n ^ 2)
    (hb : ∀ n, |δ n| ≤ 1 / 4) {x : ℝ} (hx : 0 ≤ x) (hne : ∀ n, x ≠ node n) {m : ℤ}
    (hm : |x - (m + 3 / 2)| ≤ 1 / 2) (s : Finset ℕ) (hs : ∀ n ∈ s, (n : ℤ) ≠ m) :
    ∏ n ∈ s, |((node n - δ n) ^ 2 - x ^ 2) / (node n ^ 2 - x ^ 2)| ≤
      Real.exp (3 * ((∑' n, δ n ^ 2) + ∑' k : ℤ, 1 / (k : ℝ) ^ 2)) := by
  have key : ∀ n ∈ s, |((node n - δ n) ^ 2 - x ^ 2) / (node n ^ 2 - x ^ 2)| ≤
      Real.exp (3 * (δ n ^ 2 + 1 / ((n : ℝ) - m) ^ 2)) := fun n hn ↦ by
    have h1 : 1 ≤ |(n : ℝ) - m| := by
      have : 1 ≤ |(n : ℤ) - m| := Int.one_le_abs (sub_ne_zero.2 (hs n hn))
      exact_mod_cast this
    have h2 : |(n : ℝ) - m| / 2 ≤ |node n - x| := by
      have h3 := abs_sub_abs_le_abs_add ((n : ℝ) - m) (-(x - (m + 3 / 2)))
      have h4 : (n : ℝ) - m + -(x - (m + 3 / 2)) = node n - x := by unfold node; ring
      rw [h4, abs_neg] at h3
      linarith
    have h5 : 3 * |δ n| / |node n - x| ≤ 3 * (δ n ^ 2 + 1 / ((n : ℝ) - m) ^ 2) := by
      have h6 := two_mul_le_add_sq |δ n| (1 / |(n : ℝ) - m|)
      rw [sq_abs, div_pow, one_pow, sq_abs, mul_one_div] at h6
      calc 3 * |δ n| / |node n - x| ≤ 3 * |δ n| / (|(n : ℝ) - m| / 2) := by gcongr
        _ = 3 * (2 * |δ n| / |(n : ℝ) - m|) := by ring
        _ ≤ _ := by gcongr
    refine (abs_ratio_le hb hx n (hne n)).trans (le_trans ?_ (Real.add_one_le_exp _))
    linarith
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) key).trans ?_
  rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  gcongr
  · exact hδ.sum_le_tsum s fun _ _ ↦ sq_nonneg _
  · exact sum_inv_sq_le s m

/-- The bound of the cosine at distance `u` from a zero. -/
private lemma abs_cos_le (x : ℝ) (m : ℤ) :
    |Real.cos (Real.pi * x)| ≤ Real.pi * |x - (m + 3 / 2)| := by
  have e : Real.pi * x =
      Real.pi * (x - (m + 3 / 2)) + Real.pi / 2 + ((m + 1 : ℤ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [e, Real.cos_add_int_mul_pi, abs_mul, Real.cos_add_pi_div_two, abs_neg]
  have h1 : |(-1 : ℝ) ^ (m + 1)| = 1 := by simp
  rw [h1, one_mul]
  refine Real.abs_sin_le_abs.trans ?_
  rw [abs_mul, abs_of_pos Real.pi_pos]

/-- The cosine product together with the factor nearest to `x`. -/
private lemma abs_cos_mul_prod_le {δ : ℕ → ℝ} (hδ : Summable fun n ↦ δ n ^ 2)
    (hb : ∀ n, |δ n| ≤ 1 / 4) {x : ℝ} (hne : ∀ n, x ≠ node n) (h12 : x ≠ 1 / 2)
    {m : ℤ} (hm : |x - (m + 3 / 2)| ≤ 1 / 2) (hm1 : -1 ≤ m) {N : ℕ} (hN : m < N) :
    |Real.cos (Real.pi * x) / (1 - 4 * x ^ 2)| *
        ∏ n ∈ Finset.range N, |((node n - δ n) ^ 2 - x ^ 2) / (node n ^ 2 - x ^ 2)| ≤
      Real.pi / (1 + x ^ 2) *
        Real.exp (3 * ((∑' n, δ n ^ 2) + ∑' k : ℤ, 1 / (k : ℝ) ^ 2)) := by
  have hcos := abs_cos_le x m
  have hmx : (m : ℝ) + 1 ≤ x := by linarith [(abs_le.1 hm).1]
  have hx : 0 ≤ x := by
    have : (-1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  rcases hm1.eq_or_lt with rfl | hm0
  · have hx1 : x ≤ 1 := by
      have := (abs_le.1 hm).2
      norm_num at this
      linarith
    refine mul_le_mul ?_ (prod_abs_ratio_le hδ hb hx hne hm _ fun n _ ↦ by lia)
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    have h1 : |x - 1 / 2| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 h12)
    have h2 : |1 - 4 * x ^ 2| = 2 * |x - 1 / 2| * (1 + 2 * x) := by
      rw [show 1 - 4 * x ^ 2 = -2 * (x - 1 / 2) * (1 + 2 * x) by ring, abs_mul, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ 1 + 2 * x)]
      norm_num
    have h3 : (((-1 : ℤ) : ℝ) + 3 / 2) = 1 / 2 := by norm_num
    rw [h3] at hcos
    rw [abs_div, h2]
    calc |Real.cos (Real.pi * x)| / (2 * |x - 1 / 2| * (1 + 2 * x))
        ≤ Real.pi * |x - 1 / 2| / (2 * |x - 1 / 2| * (1 + 2 * x)) := by gcongr
      _ = Real.pi / (2 * (1 + 2 * x)) := by
        rw [show 2 * |x - 1 / 2| * (1 + 2 * x) = 2 * (1 + 2 * x) * |x - 1 / 2| by ring,
          mul_div_mul_right _ _ h1]
      _ ≤ Real.pi / (1 + x ^ 2) := by
        gcongr
        nlinarith
  · lift m to ℕ using (by lia) with k
    have hk : k ∈ Finset.range N := Finset.mem_range.2 (by exact_mod_cast hN)
    rw [← Finset.mul_prod_erase _ _ hk, ← mul_assoc]
    refine mul_le_mul ?_ (prod_abs_ratio_le hδ hb hx hne hm _ fun n hn ↦ ?_)
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    swap
    · exact_mod_cast (Finset.mem_erase.1 hn).1
    have hx1 : 1 ≤ x := by
      simp only [Int.cast_natCast] at hmx
      linarith [show (0 : ℝ) ≤ k from k.cast_nonneg]
    have hl : ((k : ℤ) : ℝ) + 3 / 2 = node k := by
      unfold node
      push_cast
      ring
    rw [hl] at hcos hm
    have hlp := three_halves_le_node k
    have h1 : 0 < |x - node k| := abs_pos.2 (sub_ne_zero.2 (hne k))
    have h2 : 0 < node k + x := by linarith
    have h3 : 0 < 4 * x ^ 2 - 1 := by nlinarith
    have h4 := abs_le.1 (hb k)
    have h5 : 0 ≤ node k - δ k + x := by linarith
    have h6 : |node k - δ k - x| ≤ 3 / 4 := by
      have := abs_le.1 hm
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h7 : |node k ^ 2 - x ^ 2| = |x - node k| * (node k + x) := by
      rw [show node k ^ 2 - x ^ 2 = (node k - x) * (node k + x) by ring, abs_mul,
        abs_of_pos h2, abs_sub_comm]
    have h8 : |(node k - δ k) ^ 2 - x ^ 2| = |node k - δ k - x| * (node k - δ k + x) := by
      rw [show (node k - δ k) ^ 2 - x ^ 2 = (node k - δ k - x) * (node k - δ k + x) by ring,
        abs_mul, abs_of_nonneg h5]
    rw [abs_div, abs_div, h7, h8, abs_sub_comm 1, abs_of_pos h3]
    calc |Real.cos (Real.pi * x)| / (4 * x ^ 2 - 1) *
          (|node k - δ k - x| * (node k - δ k + x) / (|x - node k| * (node k + x)))
        ≤ Real.pi * |x - node k| / (4 * x ^ 2 - 1) *
          (3 / 4 * (2 * (node k + x)) / (|x - node k| * (node k + x))) := by
          gcongr
          linarith
      _ = Real.pi * (3 / 2) / (4 * x ^ 2 - 1) := by
        field_simp
        ring
      _ ≤ Real.pi / (1 + x ^ 2) := by
        rw [div_le_div_iff₀ h3 (by positivity), mul_assoc]
        gcongr
        nlinarith

/-- Euler's product of the cosine without its first factor: the product of `1 - x² / (n + 1/2)²`,
`n ≥ 1`, is `cos πx / (1 - 4x²)`. -/
private lemma tendsto_prod_one_sub_sq_div_node_sq {x : ℝ} (h4 : 1 - 4 * x ^ 2 ≠ 0) :
    Tendsto (fun N ↦ ∏ n ∈ Finset.range N, (1 - x ^ 2 / node n ^ 2)) atTop
      (𝓝 (Real.cos (Real.pi * x) / (1 - 4 * x ^ 2))) := by
  have h1 := (Complex.tendsto_euler_cos_prod x).comp (tendsto_add_atTop_nat 1)
  have h2 : ∀ N : ℕ, ∏ j ∈ Finset.range (N + 1), (1 - 4 * (x : ℂ) ^ 2 / (2 * (j : ℂ) + 1) ^ 2)
      = (((∏ n ∈ Finset.range N, (1 - x ^ 2 / node n ^ 2)) * (1 - 4 * x ^ 2) : ℝ) : ℂ) := by
    intro N
    rw [Finset.prod_range_succ']
    push_cast
    congr 1
    · refine Finset.prod_congr rfl fun n _ ↦ ?_
      have : (2 * ((n : ℂ) + 1) + 1) = 2 * (node n : ℂ) := by
        unfold node
        push_cast
        ring
      rw [this, mul_pow]
      ring
    · ring
  have h3 : Complex.cos (Real.pi * x) = ((Real.cos (Real.pi * x) : ℝ) : ℂ) := by push_cast; rfl
  simp only [Function.comp_def, h2, h3] at h1
  have h5 := (Filter.tendsto_ofReal_iff.1 h1).div_const (1 - 4 * x ^ 2)
  simpa only [mul_div_cancel_right₀ _ h4] using h5

/-- A partial product of (5) is the partial product of the cosine, times the factors `λ² / t²` and
`(t² - x²) / (λ² - x²)`, where `λ = n + 1/2`. -/
private lemma norm_prod_one_sub_sq_div_eq {δ : ℕ → ℝ} (hb : ∀ n, |δ n| ≤ 1 / 4) {x : ℝ}
    (hx : 0 ≤ x) (hne : ∀ n, x ≠ node n) (N : ℕ) :
    ‖∏ n ∈ Finset.range N, (1 - (x : ℂ) ^ 2 / ((node n - δ n : ℝ) : ℂ) ^ 2)‖ =
      |∏ n ∈ Finset.range N, (1 - x ^ 2 / node n ^ 2)| *
        ((∏ n ∈ Finset.range N, node n ^ 2 / (node n - δ n) ^ 2) *
          ∏ n ∈ Finset.range N, |((node n - δ n) ^ 2 - x ^ 2) / (node n ^ 2 - x ^ 2)|) := by
  rw [Finset.abs_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, norm_prod]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have hl := (node_pos n).ne'
  have ht := (node_sub_pos hb n).ne'
  have hd : node n ^ 2 - x ^ 2 ≠ 0 := by
    intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 h) with h | h
    · exact hne n h.symm
    · linarith [node_pos n]
  have e : 1 - x ^ 2 / (node n - δ n) ^ 2 = (1 - x ^ 2 / node n ^ 2) *
      (node n ^ 2 / (node n - δ n) ^ 2 *
        (((node n - δ n) ^ 2 - x ^ 2) / (node n ^ 2 - x ^ 2))) := by
    field_simp
  have e' : (1 : ℂ) - (x : ℂ) ^ 2 / ((node n - δ n : ℝ) : ℂ) ^ 2 =
      ((1 - x ^ 2 / (node n - δ n) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e', Complex.norm_real, Real.norm_eq_abs, e, abs_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ node n ^ 2 / (node n - δ n) ^ 2 by positivity)]

/-- The product of the factors `λ² / t²` is bounded. -/
private lemma prod_sq_node_div_le {δ : ℕ → ℝ} (hδ : Summable fun n ↦ δ n ^ 2)
    (hb : ∀ n, |δ n| ≤ 1 / 4) (N : ℕ) :
    ∏ n ∈ Finset.range N, node n ^ 2 / (node n - δ n) ^ 2 ≤
      Real.exp ((∑' n, δ n ^ 2) + ∑' k : ℤ, 1 / (k : ℝ) ^ 2) := by
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
    fun n _ ↦ sq_node_div_le hb n).trans ?_
  rw [← Real.exp_sum, Finset.sum_add_distrib]
  gcongr
  · exact hδ.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  · simpa using sum_inv_sq_le (Finset.range N) (-1)

/-- The bound on the real line, at the points `x ≥ 0` which are not half-integers. -/
private lemma norm_zeroProd_le_of_nonneg {δ : ℕ → ℝ} (hδ : Summable fun n ↦ δ n ^ 2)
    (hb : ∀ n, |δ n| ≤ 1 / 4) {x : ℝ} (hx : 0 ≤ x) (hhalf : ∀ k : ℤ, (k : ℝ) + 1 / 2 ≠ x) :
    ‖zeroProd (fun n ↦ node n - δ n) x‖ ≤
      Real.pi * Real.exp (4 * ((∑' n, δ n ^ 2) + ∑' k : ℤ, 1 / (k : ℝ) ^ 2)) / (1 + x ^ 2) := by
  set D := ∑' n, δ n ^ 2 with hD
  set S := ∑' k : ℤ, 1 / (k : ℝ) ^ 2 with hS
  have hne : ∀ n, x ≠ node n := fun n h ↦ hhalf (n + 1) (by rw [h, node]; push_cast; ring)
  have h12 : x ≠ 1 / 2 := fun h ↦ hhalf 0 (by rw [h]; norm_num)
  have h4 : 1 - 4 * x ^ 2 ≠ 0 := by
    intro h
    have : (x - 1 / 2) * (x + 1 / 2) = 0 := by linear_combination (-1 / 4 : ℝ) * h
    rcases mul_eq_zero.1 this with h | h
    · exact h12 (by linarith)
    · exact hhalf (-1) (by push_cast; linarith)
  have hcos : Real.cos (Real.pi * x) ≠ 0 := by
    rw [Ne, Real.cos_eq_zero_iff]
    rintro ⟨k, hk⟩
    refine hhalf k (mul_left_cancel₀ Real.pi_ne_zero ?_)
    rw [hk]
    ring
  set ψ := Real.cos (Real.pi * x) / (1 - 4 * x ^ 2) with hψ
  have hψ0 : 0 < |ψ| := abs_pos.2 (div_ne_zero hcos h4)
  set ψN : ℕ → ℝ := fun N ↦ ∏ n ∈ Finset.range N, (1 - x ^ 2 / node n ^ 2)
  have hprod := ((hasProdLocallyUniformly_zeroProd hb).hasProd (x := (x : ℂ))).tendsto_prod_nat.norm
  -- the index `m + 1` of the node nearest to `x`
  set m : ℤ := ⌊x - 1⌋ with hm
  have hm_le := Int.floor_le (x - 1)
  have hm_lt := Int.lt_floor_add_one (x - 1)
  rw [← hm] at hm_le hm_lt
  have hm1 : -1 ≤ m := by
    rw [hm, Int.le_floor]
    push_cast
    linarith
  have hmx : |x - (m + 3 / 2)| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  set B := Real.pi * Real.exp (4 * (D + S)) / (1 + x ^ 2) with hB
  have hlim : Tendsto (fun N ↦ |ψN N| * (B / |ψ|)) atTop (𝓝 B) := by
    have h := (tendsto_prod_one_sub_sq_div_node_sq h4).abs.mul_const (B / |ψ|)
    rwa [← hψ, mul_div_cancel₀ _ hψ0.ne'] at h
  refine le_of_tendsto_of_tendsto hprod hlim ?_
  filter_upwards [eventually_gt_atTop m.toNat] with N hN
  have hA := prod_sq_node_div_le hδ hb N
  have hR := abs_cos_mul_prod_le hδ hb hne h12 hmx hm1
    (N := N) (Int.toNat_lt_toNat (by lia) |>.1 (by simpa using hN))
  rw [← hψ, ← hD, ← hS] at hR
  rw [← hD, ← hS] at hA
  rw [norm_prod_one_sub_sq_div_eq hb hx hne]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [le_div_iff₀ hψ0]
  calc (∏ n ∈ Finset.range N, node n ^ 2 / (node n - δ n) ^ 2) *
        (∏ n ∈ Finset.range N, |((node n - δ n) ^ 2 - x ^ 2) / (node n ^ 2 - x ^ 2)|) * |ψ|
      = (∏ n ∈ Finset.range N, node n ^ 2 / (node n - δ n) ^ 2) *
        (|ψ| * ∏ n ∈ Finset.range N,
          |((node n - δ n) ^ 2 - x ^ 2) / (node n ^ 2 - x ^ 2)|) := by ring
    _ ≤ Real.exp (D + S) * (Real.pi / (1 + x ^ 2) * Real.exp (3 * (D + S))) :=
      mul_le_mul hA hR (mul_nonneg (abs_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)) (Real.exp_nonneg _)
    _ = B := by
      have e : Real.exp (4 * (D + S)) = Real.exp (D + S) * Real.exp (3 * (D + S)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hB, e]
      generalize Real.exp (D + S) = a
      generalize Real.exp (3 * (D + S)) = b
      ring

/-- The product is `O(1 / (1 + x²))` on the real line. -/
theorem exists_norm_zeroProd_le {δ : ℕ → ℝ} (hδ : Memℓp δ 2) (hb : ∀ n, |δ n| ≤ 1 / 4) :
    ∃ C : ℝ, ∀ x : ℝ, ‖zeroProd (fun n ↦ node n - δ n) x‖ ≤ C / (1 + x ^ 2) := by
  have hs := TauCeti.memℓp_two_iff_summable_sq.1 hδ
  set C := Real.pi * Real.exp (4 * ((∑' n, δ n ^ 2) + ∑' k : ℤ, 1 / (k : ℝ) ^ 2)) with hC
  refine ⟨C, fun x ↦ ?_⟩
  have hclosed : IsClosed {y : ℝ | ‖zeroProd (fun n ↦ node n - δ n) y‖ ≤ C / (1 + y ^ 2)} := by
    refine isClosed_le ?_ ?_
    · exact ((differentiable_zeroProd hb).continuous.comp Complex.continuous_ofReal).norm
    · exact continuous_const.div (by fun_prop) fun y ↦ by positivity
  have hdense : Dense (Set.range fun k : ℤ ↦ (k : ℝ) + 1 / 2)ᶜ :=
    (Set.countable_range _).dense_compl ℝ
  refine hclosed.closure_subset_iff.2 (fun y hy ↦ ?_) (hdense x)
  have hy' : ∀ k : ℤ, (k : ℝ) + 1 / 2 ≠ y := fun k h ↦ hy ⟨k, h⟩
  have heven : zeroProd (fun n ↦ node n - δ n) (|y| : ℝ) =
      zeroProd (fun n ↦ node n - δ n) y := by
    unfold zeroProd
    refine tprod_congr fun n ↦ ?_
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  have h := norm_zeroProd_le_of_nonneg hs hb (x := |y|) (abs_nonneg y) fun k hk ↦ by
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
    · exact hy' k (hk.trans h)
    · exact hy' (-k - 1) (by push_cast; linarith)
  rwa [heven, sq_abs, ← hC] at h

/-- The product is in `PW^1`. -/
theorem zeroProd_mem_PW {δ : ℕ → ℝ} (hδ : Memℓp δ 2) (hb : ∀ n, |δ n| ≤ 1 / 4) :
    zeroProd (fun n ↦ node n - δ n) ∈ PW 1 := by
  obtain ⟨C, hC⟩ := exists_norm_zeroProd_le hδ hb
  have hd := differentiable_zeroProd hb
  refine AnalysisToolkit.mem_paleyWienerLp_iff.2 ⟨hd, ?_, ?_⟩
  · exact AnalysisToolkit.isExpTypeLE_of_norm_le (C := 1) fun z ↦ by
      rw [one_mul]
      exact norm_zeroProd_le_exp hb z
  · rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
      (hd.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [← div_eq_mul_inv]
    exact hC x

end HB
