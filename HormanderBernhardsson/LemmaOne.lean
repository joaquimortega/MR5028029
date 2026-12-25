/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderBernhardsson.SignFormula
public import HormanderBernhardsson.SquareWave
public import HormanderBernhardsson.PointEval.Convex

/-!
# Lemma 1

Lemma 1 of the paper (Section 2): for `φ ∈ PW^1` of the form (5) with `t_n - n - 1/2` in `ℓ²`, the
function `(Φ - Ψ) * φ₂`, `φ₂(x) = sinc πx`, is in `PW²` and
`1/‖φ‖₁ ≤ 𝒞₁ ≤ 1/‖φ‖₁ + ‖φ₂ - (Φ - Ψ) * φ₂‖_∞` (`lemma1`). Also the remark after it:
`(Φ - Ψ) * φ₂` is a multiple of `φ₂` exactly if `φ` is the extremal function
(`HasForm.isExtremal_of_conv_eq`, `HasForm.conv_eq_of_isExtremal`).

The proof: by the formula for `∫ (Φ - Ψ) f` and the Plancherel–Pólya inequality,
`f ↦ ∫ (Φ - Ψ) f` is a bounded functional on `PW²` (`exists_tsum_integral_le`); the function
`(Φ - Ψ) * φ₂` is the one which represents it (`HasForm.exists_conv`). The two inequalities follow
from the duality of the extremal problem, as `Ψ` is orthogonal to `PW^1`.

Module document: `blueprint/M09_LemmaOne.md`.

## Implementation notes

* The Plancherel–Pólya inequality needs separated points; the finitely many `n` with
  `|t_n - n - 1/2| > 1/4` are bounded one by one (the paper does not mention them).
* The duality argument is the Riesz representation on the closed subspace of `L²(ℝ)` of the
  restrictions of the functions of `PW^2`; no Schwartz functions are needed in the proof of Lemma 1.
* The identity `∫ Φ φ = 1` uses that `φ` is real on `ℝ`, since `Φ` has no complex conjugate.
-/

public section

open Filter Topology PointEval MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace HB

private lemma norm_le_sqrt_normPow {f : ℂ → ℂ} (hf : f ∈ PW 2) (x : ℝ) :
    ‖f x‖ ≤ √(normPow 2 f) := by
  have h := norm_rpow_ofReal_le_pointConst_mul two_pos hf x
  rw [pointConst_two, one_mul, Real.rpow_two] at h
  exact Real.le_sqrt_of_sq_le h

/-- A function of `PW^2` is square integrable on the real line. -/
private lemma memLp_of_mem_PW_two {f : ℂ → ℂ} (hf : f ∈ PW 2) :
    MemLp (fun x : ℝ ↦ f x) 2 := by
  simpa only [ENNReal.ofReal_ofNat] using hf.2.2

/-- The norm on the real line does not change under `z ↦ -z`. -/
private lemma normPow_comp_neg (p : ℝ) (f : ℂ → ℂ) : normPow p (fun z ↦ f (-z)) = normPow p f := by
  simp only [normPow, ← Complex.ofReal_neg]
  exact integral_neg_eq_self (fun u : ℝ ↦ ‖f u‖ ^ p) volume

/-- Plancherel–Pólya for points at mutual distance `≥ 1/2`. -/
private lemma sum_sq_norm_le {f : ℂ → ℂ} (hf : f ∈ PW 2) {x : ℕ → ℝ}
    (hsep : Pairwise fun i j ↦ 1 / 2 ≤ |x i - x j|) (s : Finset ℕ) :
    ∑ i ∈ s, ‖f (x i)‖ ^ 2 ≤
      4 * Real.exp (2 * |Real.pi| * (1 / 2 / 2)) / (Real.pi * (1 / 2)) * normPow 2 f := by
  set c := 4 * Real.exp (2 * |Real.pi| * (1 / 2 / 2)) / (Real.pi * (1 / 2)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hsq : ∀ y : ℝ, ‖f y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖f y‖ ^ (2 : ℝ)) := fun y ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) two_pos.le]
  have h := AnalysisToolkit.IsExpTypeLE.tsum_enorm_rpow_comp_le_lintegral (t := Real.pi)
    (f := f) hf.2.1 hf.1 (p := 2) two_pos (x := x) (δ := 1 / 2) (by norm_num) hsep
  have hi : ∫⁻ y : ℝ, ‖f y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (normPow 2 f) := by
    simp only [hsq]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_norm_rpow_of_mem_PW two_pos hf)
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).symm
  rw [hi, ← hc, ← ENNReal.ofReal_mul hc0] at h
  have h' := (sum_le_tsum s).trans h
  simp only [hsq] at h'
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc0 (normPow_nonneg _ _))] at h'
  simpa only [Real.rpow_two] using h'

/-- The sum of the squares of `f` at points near the nodes `n + 1/2` is bounded by the norm. -/
private lemma exists_sum_sq_le {n₀ : ℕ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ PW 2, ∀ x : ℕ → ℝ, (∀ n, n₀ ≤ n → |x n - node n| ≤ 1 / 4) →
      ∀ s : Finset ℕ, ∑ i ∈ s, ‖f (x i)‖ ^ 2 ≤ C * normPow 2 f := by
  set c := 4 * Real.exp (2 * |Real.pi| * (1 / 2 / 2)) / (Real.pi * (1 / 2))
  refine ⟨n₀ + c, by positivity, fun f hf x hx s ↦ ?_⟩
  have hM := normPow_nonneg 2 f
  set y : ℕ → ℝ := fun n ↦ if n₀ ≤ n then x n else node n with hy
  have hyn : ∀ n, |y n - node n| ≤ 1 / 4 := fun n ↦ by
    simp only [hy]
    split_ifs with h
    · exact hx n h
    · rw [sub_self, abs_zero]
      norm_num
  have hsep : Pairwise fun i j ↦ 1 / 2 ≤ |y i - y j| := fun i j hij ↦ by
    have h1 : (1 : ℝ) ≤ |node i - node j| := by
      have h : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (by omega)
      have h' : (1 : ℝ) ≤ |(i : ℝ) - j| := by exact_mod_cast h
      simpa only [node, add_sub_add_right_eq_sub] using h'
    have hi := abs_le.1 (hyn i)
    have hj := abs_le.1 (hyn j)
    rcases le_abs'.1 h1 with h | h
    · exact le_abs'.2 (.inl (by linarith [hi.2, hj.1]))
    · exact le_abs'.2 (.inr (by linarith [hi.1, hj.2]))
  have hbound : ∀ i, ‖f (x i)‖ ^ 2 ≤ ‖f (y i)‖ ^ 2 +
      if i ∈ Finset.range n₀ then normPow 2 f else 0 := fun i ↦ by
    by_cases h : n₀ ≤ i
    · rw [ite_eq_right (by simpa using h), add_zero]
      simp only [hy, ite_eq_left h, le_refl]
    · rw [ite_eq_left (by simpa using h)]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_sqrt_normPow hf (x i)) 2
      rw [Real.sq_sqrt hM] at h1
      exact h1.trans (le_add_of_nonneg_left (sq_nonneg _))
  refine (Finset.sum_le_sum fun i _ ↦ hbound i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, add_mul,
    add_comm]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hM) (sum_sq_norm_le hf hsep s)
  exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_range n₀).le

/-- The estimate behind the duality argument in the proof of Lemma 1 (Cauchy–Schwarz and
Plancherel–Pólya): for `f ∈ PW²`, `∑ ∫_{I_n} (|f(x)| + |f(-x)|) dx ≤ C ‖f‖₂`, with `I_n` the
interval between `t_n` and `n + 1/2`. -/
theorem exists_tsum_integral_le {t : ℕ → ℝ} (ht : Memℓp (fun n ↦ t n - node n) 2) :
    ∃ C : ℝ, ∀ f ∈ PW 2,
      Summable (fun n ↦ ∫ x in uIoc (t n) (node n), (‖f x‖ + ‖f (-x : ℝ)‖)) ∧
        ∑' n, ∫ x in uIoc (t n) (node n), (‖f x‖ + ‖f (-x : ℝ)‖) ≤ C * √(normPow 2 f) := by
  have hδ := TauCeti.memℓp_two_iff_summable_sq.1 ht
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n, n₀ ≤ n → |t n - node n| ≤ 1 / 4 := by
    obtain ⟨n₀, h⟩ := eventually_atTop.1
      (hδ.tendsto_atTop_zero.eventually_le_const (by norm_num : (0 : ℝ) < (1 / 4) ^ 2))
    exact ⟨n₀, fun n hn ↦ abs_le_of_sq_le_sq (h n hn) (by norm_num)⟩
  obtain ⟨C, hC0, hC⟩ := exists_sum_sq_le (n₀ := n₀)
  set D := ∑' n, (t n - node n) ^ 2 with hD
  refine ⟨√D * √(4 * C), fun f hf ↦ ?_⟩
  have hfc := continuous_ofReal_comp hf
  have hfn : Continuous fun x : ℝ ↦ f (-x : ℝ) := hfc.comp continuous_neg
  have hx : ∀ n, ∃ x ∈ uIcc (t n) (node n), IsMaxOn (fun x : ℝ ↦ ‖f x‖) (uIcc (t n) (node n)) x :=
    fun n ↦ isCompact_uIcc.exists_isMaxOn nonempty_uIcc hfc.norm.continuousOn
  have hy : ∀ n, ∃ y ∈ uIcc (t n) (node n),
      IsMaxOn (fun x : ℝ ↦ ‖f (-x : ℝ)‖) (uIcc (t n) (node n)) y :=
    fun n ↦ isCompact_uIcc.exists_isMaxOn nonempty_uIcc hfn.norm.continuousOn
  choose x hxm hxmax using hx
  choose y hym hymax using hy
  have hnear : ∀ (n : ℕ) (z : ℝ), n₀ ≤ n → z ∈ uIcc (t n) (node n) → |z - node n| ≤ 1 / 4 :=
    fun n z hn hz ↦
      (abs_sub_left_of_mem_uIcc (uIcc_comm (t n) (node n) ▸ hz)).trans (hn₀ n hn)
  set A : ℕ → ℝ := fun n ↦ ‖f (x n)‖ + ‖f (-y n : ℝ)‖
  have hA0 : ∀ n, 0 ≤ A n := fun n ↦ by positivity
  have hAsum : ∀ s : Finset ℕ, ∑ n ∈ s, A n ^ 2 ≤ 4 * C * normPow 2 f := fun s ↦ by
    have h1 := hC f hf x (fun n hn ↦ hnear n _ hn (hxm n)) s
    have hg : (fun z ↦ f (-z)) ∈ PW 2 := comp_neg_mem_PW hf
    have h2 := hC _ hg y (fun n hn ↦ hnear n _ hn (hym n)) s
    rw [normPow_comp_neg] at h2
    simp only [← Complex.ofReal_neg] at h2
    have h3 : ∑ n ∈ s, A n ^ 2 ≤
        ∑ n ∈ s, 2 * (‖f (x n)‖ ^ 2 + ‖f (-y n : ℝ)‖ ^ 2) :=
      Finset.sum_le_sum fun n _ ↦ add_sq_le
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h3
    linarith
  have hAs : Summable fun n ↦ A n ^ 2 := summable_of_sum_le (fun _ ↦ sq_nonneg _) hAsum
  have hAt : ∑' n, A n ^ 2 ≤ 4 * C * normPow 2 f :=
    Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hAsum
  set d : ℕ → ℝ := fun n ↦ |t n - node n| with hd
  have hds : Summable fun n ↦ d n ^ (2 : ℝ) := by
    simpa only [hd, Real.rpow_two, sq_abs] using hδ
  have hAs' : Summable fun n ↦ A n ^ (2 : ℝ) := by simpa only [Real.rpow_two] using hAs
  have hsm := Real.summable_mul_of_Lp_Lq_of_nonneg Real.HolderConjugate.two_two
    (fun n ↦ abs_nonneg _) hA0 hds hAs'
  have hcs := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (fun n ↦ abs_nonneg _) hA0 hds hAs'
  have hle : ∀ n, ∫ u in uIoc (t n) (node n), (‖f u‖ + ‖f (-u : ℝ)‖) ≤ d n * A n := fun n ↦ by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := uIoc (t n) (node n))
      (f := fun u : ℝ ↦ ‖f u‖ + ‖f (-u : ℝ)‖) (C := A n) measure_Ioc_lt_top fun u hu ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact add_le_add (hxmax n (uIoc_subset_uIcc hu)) (hymax n (uIoc_subset_uIcc hu))
    rw [measureReal_def, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _), abs_sub_comm,
      mul_comm] at h
    exact (le_abs_self _).trans h
  have h0 : ∀ n, 0 ≤ ∫ u in uIoc (t n) (node n), (‖f u‖ + ‖f (-u : ℝ)‖) := fun n ↦
    integral_nonneg fun _ ↦ by positivity
  have hs := Summable.of_nonneg_of_le h0 hle hsm
  refine ⟨hs, (hs.tsum_le_tsum hle hsm).trans (hcs.trans ?_)⟩
  simp only [← Real.sqrt_eq_rpow, Real.rpow_two]
  rw [mul_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ 4 * C)]
  simp only [sq_abs, ← hD]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAt) (Real.sqrt_nonneg _)

/-- The bound for the functional `f ↦ ∫ (Φ - Ψ) f` on `PW^2`. -/
private lemma HasForm.exists_norm_integral_le {φ : ℂ → ℂ} {t : ℕ → ℝ} (h : HasForm φ t)
    (hφ : φ ∈ PW 1) (ht : Memℓp (fun n ↦ t n - node n) 2) :
    ∃ C : ℝ, ∀ f ∈ PW 2, Integrable (fun x : ℝ ↦ diffFun φ x * f x) ∧
      ‖∫ x : ℝ, diffFun φ x * f x‖ ≤ C * √(normPow 2 f) := by
  obtain ⟨C, hC⟩ := exists_tsum_integral_le ht
  have hN := h.normPow_pos hφ
  refine ⟨2 / normPow 1 φ * (C + 1), fun f hf ↦ ?_⟩
  have hfc := continuous_ofReal_comp hf
  obtain ⟨hs, hle⟩ := hC f hf
  obtain ⟨hi, hsum⟩ := h.integral_diffFun_mul hφ (tendsto_atTop_of_memℓp ht) hfc hs
  refine ⟨hi, ?_⟩
  have h1 : ‖(normPow 1 φ : ℂ) / 2 * (∫ x : ℝ, diffFun φ x * f x) -
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2), f x‖ ≤ C * √(normPow 2 f) := by
    rw [← hsum.tsum_eq]
    refine (tsum_of_norm_bounded hs.hasSum fun n ↦ ?_).trans hle
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    exact integral_mono
      ((hfc.add (hfc.comp continuous_neg)).norm.integrableOn_uIcc.mono_set uIoc_subset_uIcc)
      ((hfc.norm.add (hfc.comp continuous_neg).norm).integrableOn_uIcc.mono_set
        uIoc_subset_uIcc) fun _ ↦ norm_add_le _ _
  have h2 : ‖∫ x in (-(1 / 2) : ℝ)..(1 / 2), f x‖ ≤ √(normPow 2 f) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      fun x _ ↦ norm_le_sqrt_normPow hf x).trans_eq ?_
    norm_num
  have h3 := (norm_le_norm_add_norm_sub' ((normPow 1 φ : ℂ) / 2 *
    ∫ x : ℝ, diffFun φ x * f x) (∫ x in (-(1 / 2) : ℝ)..(1 / 2), f x)).trans (add_le_add h2 h1)
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hN.le, Complex.norm_ofNat] at h3
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hN]
  linarith

/-- The `L²` norm of a class represented by `F ∈ PW^2`. -/
private lemma norm_eq_sqrt_normPow {F : ℂ → ℂ} (hF : F ∈ PW 2) {g : Lp ℂ 2 (volume : Measure ℝ)}
    (hg : g =ᵐ[volume] fun x : ℝ ↦ F x) : ‖g‖ = √(normPow 2 F) := by
  rw [Lp.norm_def, eLpNorm_congr_ae hg,
    (memLp_of_mem_PW_two hF).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
    Real.sqrt_eq_rpow, one_div]
  rfl

private lemma mem_PW_two_iff {F : ℂ → ℂ} :
    F ∈ PW 2 ↔ F ∈ TauCeti.paleyWienerSpace Real.pi Real.pi_pos.le := by
  rw [PW, ENNReal.ofReal_ofNat, AnalysisToolkit.paleyWienerLp_two Real.pi_pos.le]

/-- Riesz representation of the functional `f ↦ ∫ D f` on `PW^2`. -/
private lemma exists_mem_PW_two_integral_eq {D : ℝ → ℂ} {C : ℝ}
    (hD : ∀ f ∈ PW 2, Integrable (fun x : ℝ ↦ D x * f x) ∧
      ‖∫ x : ℝ, D x * f x‖ ≤ C * √(normPow 2 f)) :
    ∃ H ∈ PW 2, ∀ f ∈ PW 2, ∫ x : ℝ, D x * f x = ∫ x : ℝ, H x * f x := by
  set S := TauCeti.paleyWienerBoundarySpace Real.pi Real.pi_pos.le
  have : CompleteSpace S :=
    (TauCeti.isClosed_paleyWienerBoundarySpace Real.pi_pos.le).completeSpace_coe
  have hrep : ∀ g : S, ∃ F ∈ PW 2, ((g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ F x := fun g ↦ by
    obtain ⟨F, hF, he⟩ := (TauCeti.mem_paleyWienerBoundarySpace_iff Real.pi_pos.le).1 g.property
    exact ⟨F, mem_PW_two_iff.2 hF, he⟩
  have hae : ∀ (g : Lp ℂ 2 (volume : Measure ℝ)) (F : ℂ → ℂ), (g =ᵐ[volume] fun x : ℝ ↦ F x) →
      (fun x ↦ D x * g x) =ᵐ[volume] fun x ↦ D x * F x := fun g F he ↦
    he.mono fun x hx ↦ by simp only [hx]
  have hint : ∀ g : S, Integrable fun x ↦ D x * (g : Lp ℂ 2 (volume : Measure ℝ)) x := fun g ↦ by
    obtain ⟨F, hF, he⟩ := hrep g
    exact (hD F hF).1.congr (hae _ F he).symm
  let L : S →ₗ[ℂ] ℂ :=
    { toFun := fun g ↦ ∫ x, D x * (g : Lp ℂ 2 (volume : Measure ℝ)) x
      map_add' := fun g₁ g₂ ↦ by
        rw [← integral_add (hint g₁) (hint g₂)]
        refine integral_congr_ae ((Lp.coeFn_add (g₁ : Lp ℂ 2 (volume : Measure ℝ))
          (g₂ : Lp ℂ 2 (volume : Measure ℝ))).mono
          fun x hx ↦ ?_)
        simp only [Submodule.coe_add, hx, Pi.add_apply, mul_add]
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae ((Lp.coeFn_smul c (g : Lp ℂ 2 (volume : Measure ℝ))).mono
          fun x hx ↦ ?_)
        simp only [Submodule.coe_smul, hx, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
  have hL : ∀ g : S, ‖L g‖ ≤ C * ‖g‖ := fun g ↦ by
    obtain ⟨F, hF, he⟩ := hrep g
    change ‖∫ x, D x * (g : Lp ℂ 2 (volume : Measure ℝ)) x‖ ≤
      C * ‖(g : Lp ℂ 2 (volume : Measure ℝ))‖
    rw [integral_congr_ae (hae _ F he), norm_eq_sqrt_normPow hF he]
    exact (hD F hF).2
  set h : S := (InnerProductSpace.toDual ℂ S).symm (L.mkContinuous C hL) with hh
  obtain ⟨K, hK, heK⟩ := hrep h
  refine ⟨fun z ↦ conj (K (conj z)), AnalysisToolkit.conj_conj_mem_paleyWienerLp hK,
    fun f hf ↦ ?_⟩
  obtain ⟨g, hg, hgf⟩ : ∃ g : S, L g = ∫ x : ℝ, D x * f x ∧
      ((g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ f x := by
    have hm := memLp_of_mem_PW_two hf
    have hmem : hm.toLp _ ∈ S := (TauCeti.mem_paleyWienerBoundarySpace_iff Real.pi_pos.le).2
      ⟨f, mem_PW_two_iff.1 hf, hm.coeFn_toLp⟩
    exact ⟨⟨_, hmem⟩, integral_congr_ae (hae _ f hm.coeFn_toLp), hm.coeFn_toLp⟩
  have hr : inner ℂ h g = L g := by
    rw [hh, InnerProductSpace.toDual_symm_apply]
    rfl
  rw [← hg, ← hr, Submodule.coe_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [heK, hgf] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

/-- For every real `y`, the function `x ↦ sinc π(y - x)` is (the restriction to `ℝ` of) a function
of `PW^2`: a translate of the reproducing kernel. -/
theorem exists_mem_PW_two_sinc (y : ℝ) :
    ∃ k ∈ PW 2, ∀ x : ℝ, k x = (Real.sinc (Real.pi * (y - x)) : ℂ) := by
  have h : TauCeti.paleyWienerKernel Real.pi 0 ∈ PW 2 := by
    rw [PW, ENNReal.ofReal_ofNat]
    exact kernel_mem
  refine ⟨fun z ↦ TauCeti.paleyWienerKernel Real.pi 0 (z + (-y : ℝ)),
    AnalysisToolkit.comp_add_ofReal_mem_paleyWienerLp h (-y), fun x ↦ ?_⟩
  dsimp only
  rw [← Complex.ofReal_add, kernel_ofReal, ← Real.sinc_neg]
  congr 2
  ring

/-- The reproducing formula of `PW^2` at a real point. -/
private lemma integral_mul_sinc_sub {H : ℂ → ℂ} (hH : H ∈ PW 2) (y : ℝ) :
    ∫ x : ℝ, H x * (Real.sinc (Real.pi * (y - x)) : ℂ) = H y := by
  have h := integral_mul_sinc (AnalysisToolkit.comp_add_ofReal_mem_paleyWienerLp hH y :
    (fun z ↦ H (z + y)) ∈ PW 2)
  rw [zero_add] at h
  rw [← h, ← integral_add_right_eq_self
    (fun x : ℝ ↦ H x * (Real.sinc (Real.pi * (y - x)) : ℂ)) y]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Complex.ofReal_add]
  rw [show y - (x + y) = -x by ring, mul_neg, Real.sinc_neg]

/-- **Lemma 1**, first part: `(Φ - Ψ) * φ₂` is (the restriction to `ℝ` of) a function `H` of `PW²`.
The second property is the duality of the proof: `∫ (Φ - Ψ) f = ∫ H f` for `f ∈ PW²`. -/
theorem HasForm.exists_conv {φ : ℂ → ℂ} {t : ℕ → ℝ} (h : HasForm φ t) (hφ : φ ∈ PW 1)
    (ht : Memℓp (fun n ↦ t n - node n) 2) :
    ∃ H ∈ PW 2,
      (∀ y : ℝ, Integrable (fun x : ℝ ↦ diffFun φ x * (Real.sinc (Real.pi * (y - x)) : ℂ)) ∧
        H y = ∫ x : ℝ, diffFun φ x * (Real.sinc (Real.pi * (y - x)) : ℂ)) ∧
      ∀ f ∈ PW 2, Integrable (fun x : ℝ ↦ diffFun φ x * f x) ∧
        ∫ x : ℝ, diffFun φ x * f x = ∫ x : ℝ, H x * f x := by
  obtain ⟨C, hC⟩ := h.exists_norm_integral_le hφ ht
  obtain ⟨H, hH, hd⟩ := exists_mem_PW_two_integral_eq hC
  refine ⟨H, hH, fun y ↦ ?_, fun f hf ↦ ⟨(hC f hf).1, hd f hf⟩⟩
  obtain ⟨k, hk, hks⟩ := exists_mem_PW_two_sinc y
  have h1 := hd k hk
  simp only [hks] at h1
  refine ⟨?_, (h1.trans (integral_mul_sinc_sub hH y)).symm⟩
  simpa only [hks] using (hC k hk).1

private lemma mem_PW_two_of_mem_PW_one {f : ℂ → ℂ} (hf : f ∈ PW 1) : f ∈ PW 2 :=
  AnalysisToolkit.paleyWienerLp_mono_exponent (ENNReal.ofReal_le_ofReal one_le_two) hf

/-- On `PW^1` the function `Ψ` does not contribute. -/
private lemma integral_diffFun_mul_eq {φ : ℂ → ℂ} (hφ : φ ∈ PW 1) {f : ℂ → ℂ} (hf : f ∈ PW 1) :
    ∫ x : ℝ, diffFun φ x * f x = ∫ x : ℝ, dualFun 1 φ x * f x := by
  obtain ⟨hi, h0⟩ := integral_squareFun_mul φ hf
  have hd : Integrable fun x : ℝ ↦ dualFun 1 φ x * f x := by
    simpa only [mul_comm] using integrable_mul_dualFun_of_memLp le_rfl hφ (g := fun x : ℝ ↦ f x)
      (by simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable]
        using integrable_of_mem_PW_one hf)
  simp only [diffFun, sub_mul]
  rw [integral_sub hd hi, h0, sub_zero]

private lemma integral_sinc_mul {f : ℂ → ℂ} (hf : f ∈ PW 1) :
    ∫ x : ℝ, (Real.sinc (Real.pi * x) : ℂ) * f x = f 0 := by
  simp only [mul_comm ((Real.sinc _ : ℝ) : ℂ)]
  exact integral_mul_sinc (mem_PW_two_of_mem_PW_one hf)

/-- **Lemma 1.** If `φ ∈ PW^1` has the form (5) and `t_n - n - 1/2` is in `ℓ²`, then `(Φ - Ψ) * φ₂`
is in `PW²` and `1/‖φ‖₁ ≤ 𝒞₁ ≤ 1/‖φ‖₁ + ‖φ₂ - (Φ - Ψ) * φ₂‖_∞`, with `φ₂(x) = sinc πx`. -/
theorem lemma1 {φ : ℂ → ℂ} {t : ℕ → ℝ} (h : HasForm φ t) (hφ : φ ∈ PW 1)
    (ht : Memℓp (fun n ↦ t n - node n) 2) :
    ∃ H ∈ PW 2,
      (∀ y : ℝ, Integrable (fun x : ℝ ↦ diffFun φ x * (Real.sinc (Real.pi * (y - x)) : ℂ)) ∧
        H y = ∫ x : ℝ, diffFun φ x * (Real.sinc (Real.pi * (y - x)) : ℂ)) ∧
      1 / normPow 1 φ ≤ pointConst 1 ∧
      ENNReal.ofReal (pointConst 1) ≤ ENNReal.ofReal (1 / normPow 1 φ) +
        eLpNorm (fun x : ℝ ↦ (Real.sinc (Real.pi * x) : ℂ) - H x) ⊤ := by
  obtain ⟨H, hH, hconv, hdual⟩ := h.exists_conv hφ ht
  have hN := h.normPow_pos hφ
  have h0 := h.apply_zero
  refine ⟨H, hH, hconv, ?_, ?_⟩
  · have h1 := norm_rpow_le_pointConst_mul one_pos hφ
    rw [h0, norm_one, Real.one_rpow] at h1
    rwa [div_le_iff₀ hN]
  set e : ℝ → ℂ := fun x ↦ (Real.sinc (Real.pi * x) : ℂ) - H x with he
  rcases eq_or_ne (eLpNorm e ⊤) ⊤ with htop | htop
  · rw [htop, add_top]
    exact le_top
  set M := (eLpNorm e ⊤).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hec : Continuous e :=
    (Complex.continuous_ofReal.comp (Real.continuous_sinc.comp (continuous_const_mul _))).sub
      (continuous_ofReal_comp hH)
  have hae : ∀ᵐ x : ℝ, ‖e x‖ ≤ M := by
    rw [eLpNorm_exponent_top hec.aestronglyMeasurable] at htop hM
    filter_upwards [eNorm_ae_le_eLpNormEssSup e volume] with x hx
    rw [hM, ← toReal_eNorm]
    exact ENNReal.toReal_mono htop hx
  have key := (pointConst_rpow_le_of_dual le_rfl hφ h0 hM0 fun f hf ↦ ?_).2
  · rw [div_one, Real.rpow_one, Real.rpow_neg_one, inv_eq_one_div] at key
    rw [← ENNReal.ofReal_toReal htop, ← hM,
      ← ENNReal.ofReal_add (one_div_nonneg.2 hN.le) hM0]
    exact ENNReal.ofReal_le_ofReal key
  set g : ℂ → ℂ := fun z ↦ f (-z) with hg
  have hgm : g ∈ PW 1 := comp_neg_mem_PW hf
  have hg2 := mem_PW_two_of_mem_PW_one hgm
  have eg : ∀ x : ℝ, f (-x) = g x := fun _ ↦ rfl
  have eN : normPow 1 f = ∫ x : ℝ, ‖g x‖ := by
    rw [← normPow_comp_neg]
    simp only [normPow, Real.rpow_one, hg]
  have hsg : Integrable fun x : ℝ ↦ (Real.sinc (Real.pi * x) : ℂ) * g x :=
    (integrable_of_mem_PW_one hgm).bdd_mul (c := 1)
      (Complex.continuous_ofReal.comp (Real.continuous_sinc.comp
        (continuous_const_mul _))).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Complex.norm_real]
        exact Real.abs_sinc_le_one _)
  have hHg : Integrable fun x : ℝ ↦ H x * g x :=
    (memLp_of_mem_PW_two hH).integrable_mul (memLp_of_mem_PW_two hg2)
  have hmain : f 0 - ∫ x : ℝ, dualFun 1 φ x * f (-x) = ∫ x : ℝ, e x * g x := by
    have h1 : f 0 = g 0 := by simp only [hg, neg_zero]
    simp only [eg, he, sub_mul]
    rw [h1, integral_sub hsg hHg, integral_sinc_mul hgm, ← (hdual g hg2).2,
      integral_diffFun_mul_eq hφ hgm]
  rw [hmain, div_one, Real.rpow_one, eN, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_of_mem_PW_one hgm).norm.const_mul M) ?_
  filter_upwards [hae] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- The remark after Lemma 1: if `(Φ - Ψ) * φ₂ = c φ₂` for a constant `c`, then `c = 1` and `φ` is
the extremal function. -/
theorem HasForm.isExtremal_of_conv_eq {φ : ℂ → ℂ} {t : ℕ → ℝ} (h : HasForm φ t) (hφ : φ ∈ PW 1)
    (ht : Memℓp (fun n ↦ t n - node n) 2) {c : ℂ}
    (hc : ∀ y : ℝ, ∫ x : ℝ, diffFun φ x * (Real.sinc (Real.pi * (y - x)) : ℂ) =
      c * (Real.sinc (Real.pi * y) : ℂ)) : c = 1 ∧ IsExtremal 1 φ := by
  obtain ⟨H, -, hconv, hdual⟩ := h.exists_conv hφ ht
  have hN := h.normPow_pos hφ
  have h0 := h.apply_zero
  have hHc : ∀ y : ℝ, H y = c * (Real.sinc (Real.pi * y) : ℂ) := fun y ↦
    (hconv y).2.trans (hc y)
  have key : ∀ f ∈ PW 1, ∫ x : ℝ, dualFun 1 φ x * f x = c * f 0 := fun f hf ↦ by
    rw [← integral_diffFun_mul_eq hφ hf, (hdual f (mem_PW_two_of_mem_PW_one hf)).2]
    simp only [hHc, mul_assoc]
    rw [integral_const_mul, integral_sinc_mul hf]
  have hφφ : ∫ x : ℝ, dualFun 1 φ x * φ x = 1 := by
    have e : ∀ x : ℝ, dualFun 1 φ x * φ x = ((‖φ x‖ / normPow 1 φ : ℝ) : ℂ) := fun x ↦ by
      obtain ⟨r, hr⟩ := h.exists_ofReal x
      rw [dualFun, hr, Complex.norm_real, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one,
        mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      rw [Real.norm_eq_abs]
      field_simp
      rw [sq_abs]
    simp only [e]
    rw [integral_complex_ofReal, integral_div]
    have : ∫ x : ℝ, ‖φ x‖ = normPow 1 φ := by simp only [normPow, Real.rpow_one]
    rw [this, div_self hN.ne', Complex.ofReal_one]
  have hc1 : c = 1 := by
    have h1 := key φ hφ
    rwa [hφφ, h0, mul_one, eq_comm] at h1
  refine ⟨hc1, (isExtremal_iff_forall_integral_mul_dualFun le_rfl hφ fun h ↦ ?_).2 fun f hf ↦ ?_⟩
  · rw [h] at h0
    exact zero_ne_one h0
  · simp only [mul_comm (f _)]
    rw [key f hf, hc1, one_mul]

/-- The converse: for the extremal function, `(Φ - Ψ) * φ₂ = φ₂`. -/
theorem HasForm.conv_eq_of_isExtremal {φ : ℂ → ℂ} {t : ℕ → ℝ} (h : HasForm φ t)
    (hφ : IsExtremal 1 φ) (ht : Memℓp (fun n ↦ t n - node n) 2) (y : ℝ) :
    ∫ x : ℝ, diffFun φ x * (Real.sinc (Real.pi * (y - x)) : ℂ) =
      (Real.sinc (Real.pi * y) : ℂ) := by
  obtain ⟨H, hH, hconv, hdual⟩ := h.exists_conv hφ.1 ht
  rw [← (hconv y).2]
  have h0 : φ ≠ 0 := fun h0 ↦ by
    have := hφ.2.1
    rw [h0] at this
    exact zero_ne_one this
  have hrep := (isExtremal_iff_forall_integral_mul_dualFun le_rfl hφ.1 h0).1 hφ
  obtain ⟨K, hK, hKs⟩ := exists_mem_PW_two_sinc 0
  have hKx : ∀ x : ℝ, K x = (Real.sinc (Real.pi * x) : ℂ) := fun x ↦ by
    rw [hKs, zero_sub, mul_neg, Real.sinc_neg]
  set G : ℂ → ℂ := H - K with hG
  have hGm : G ∈ PW 2 := sub_mem hH hK
  have horth : ∀ f ∈ PW 1, ∫ x : ℝ, G x * f x = 0 := fun f hf ↦ by
    have hf2 := mem_PW_two_of_mem_PW_one hf
    have h1 : Integrable fun x : ℝ ↦ H x * f x :=
      (memLp_of_mem_PW_two hH).integrable_mul (memLp_of_mem_PW_two hf2)
    have h2 : Integrable fun x : ℝ ↦ K x * f x :=
      (memLp_of_mem_PW_two hK).integrable_mul (memLp_of_mem_PW_two hf2)
    simp only [hG, Pi.sub_apply, sub_mul]
    rw [integral_sub h1 h2, ← (hdual f hf2).2, integral_diffFun_mul_eq hφ.1 hf]
    simp only [hKx]
    rw [integral_sinc_mul hf, ← hrep f hf, sub_eq_zero]
    simp only [mul_comm (dualFun 1 φ _)]
  obtain ⟨k, hk, hks⟩ := exists_mem_PW_two_sinc y
  have hGk : ∫ x : ℝ, G x * k x = 0 := by
    obtain ⟨F, s, hF, hFs, -, -, hlim⟩ := exists_schwartz_approx one_le_two hk
    have hF1 : ∀ n, F n ∈ PW 1 := fun n ↦ by
      refine ⟨(hF n).1, (hF n).2.1, ?_⟩
      rw [ENNReal.ofReal_one]
      simp only [hFs]
      exact (s n).memLp 1 one_ne_zero
    have hGc : MemLp (fun x : ℝ ↦ conj (G x)) 2 := (memLp_of_mem_PW_two hGm).star
    have hinner : ∀ (u : ℂ → ℂ) (hu : MemLp (fun x : ℝ ↦ u x) 2),
        inner ℂ (hGc.toLp _) (hu.toLp _) = ∫ x : ℝ, G x * u x := fun u hu ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hGc.coeFn_toLp, hu.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, Complex.conj_conj, mul_comm]
    have hlim' : Tendsto (fun n ↦ (memLp_of_mem_PW_two (hF n)).toLp _) atTop
        (𝓝 ((memLp_of_mem_PW_two hk).toLp _)) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
      rw [ENNReal.ofReal_ofNat] at hlim
      exact hlim
    have h1 := (tendsto_const_nhds (x := hGc.toLp _)).inner (𝕜 := ℂ) hlim'
    simp only [hinner, horth _ (hF1 _)] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  simp only [hks] at hGk
  rw [integral_mul_sinc_sub hGm] at hGk
  rw [← hKx]
  exact sub_eq_zero.1 hGk

end HB
