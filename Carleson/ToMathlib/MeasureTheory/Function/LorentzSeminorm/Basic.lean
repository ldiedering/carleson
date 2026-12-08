module

public import Carleson.ToMathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Carleson.ToMathlib.MeasureTheory.Function.LorentzSeminorm.Defs
public import Carleson.ToMathlib.MeasureTheory.Integral.Layercake
public import Carleson.ToMathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Carleson.ToMathlib.MeasureTheory.Function.LpNorm.Misc
public import Carleson.ToMathlib.Topology.ContinuousOn

/-!
# Basic properties of the Lorentz seminorm

This file contains basic properties of `eLorentzNorm`, analogous to those of `eLpNorm` in
`Mathlib.MeasureTheory.Function.LpSeminorm.Basic`.

## Main results

* `eLorentzNorm_congr_ae`, `eLorentzNorm_congr_enorm_ae`: the Lorentz seminorm only depends on
  the almost everywhere class of `‖f‖ₑ`.
* `eLorentzNorm_eq_zero_iff`: for `p ≠ 0` and `q ≠ 0`, the Lorentz seminorm of `f` vanishes iff
  `f` is almost everywhere zero.
* `eLorentzNorm_eq_eLpNorm`: `eLorentzNorm f p p μ = eLpNorm f p μ`.
* `eLorentzNorm_indicator_const`: the Lorentz seminorm of `s.indicator fun _ ↦ a`.
-/

-- Upstreaming status: more analogues to mathlib lemmas about eLpNorm could be added

public section

noncomputable section

open TopologicalSpace MeasureTheory Filter

open scoped NNReal ENNReal Topology

variable {α ε ε' : Type*} {m m0 : MeasurableSpace α} {p q : ℝ≥0∞} {μ : Measure α} [ENorm ε]
  [ENorm ε']

namespace MeasureTheory

theorem eLorentzNorm_congr_enorm_ae [TopologicalSpace ε] [TopologicalSpace ε'] {f : α → ε'}
    {g : α → ε} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ₑ = ‖g x‖ₑ) :
    eLorentzNorm f p q μ = eLorentzNorm g p q μ :=
  le_antisymm (eLorentzNorm_mono_enorm_ae hf (EventuallyEq.le hfg))
    (eLorentzNorm_mono_enorm_ae hg (EventuallyEq.symm hfg).le)

theorem eLorentzNorm_congr_ae [TopologicalSpace ε'] {f g : α → ε'} (hfg : f =ᵐ[μ] g) :
    eLorentzNorm f p q μ = eLorentzNorm g p q μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact eLorentzNorm_congr_enorm_ae hf (hf.congr hfg) <| hfg.mono fun _x hx => hx ▸ rfl
  · rw [eLorentzNorm_of_not_aestronglyMeasurable hf,
      eLorentzNorm_of_not_aestronglyMeasurable ((aestronglyMeasurable_congr hfg).not.mp hf)]

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] in
@[simp]
theorem eLorentzNorm_enorm {f : α → ε} (hf : AEStronglyMeasurable f μ) :
    eLorentzNorm (fun x ↦ ‖f x‖ₑ) p q μ = eLorentzNorm f p q μ :=
  eLorentzNorm_congr_enorm_ae hf.enorm.aestronglyMeasurable hf <|
    Eventually.of_forall fun _ => enorm_enorm _

lemma eLorentzNorm'_zero_of_ae_enorm_zero {f : α → ε} (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞)
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0) :
    eLorentzNorm' f p q μ = 0 := by
  have hp : 0 < p.toReal⁻¹ := inv_pos.mpr (ENNReal.toReal_pos p_ne_zero p_ne_top)
  simp [eLorentzNorm', distribution_eq_zero_of_ae_zero_enorm (f := f) h,
    ENNReal.zero_rpow_of_pos hp]

section ESeminormedAddMonoid

variable {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]

lemma eLorentzNorm_zero_of_ae_enorm_zero' {f : α → ε} (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0) :
    eLorentzNorm f p q μ = 0 := by
  have hess : eLpNormEssSup f μ = 0 := ENNReal.essSup_eq_zero_iff.mpr h
  by_cases p_zero : p = 0
  · simp [eLorentzNorm, hf, p_zero]
  by_cases p_top : p = ∞
  · simp [eLorentzNorm, hf, p_top, hess]
  rw [eLorentzNorm_eq_eLorentzNorm' p_zero p_top hf]
  exact eLorentzNorm'_zero_of_ae_enorm_zero p_zero p_top h

lemma eLorentzNorm'_eq_zero_of_ae_zero {f : α → ε} (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞)
    (h : f =ᵐ[μ] 0) :
    eLorentzNorm' f p q μ = 0 :=
  eLorentzNorm'_zero_of_ae_enorm_zero p_ne_zero p_ne_top <| by
    filter_upwards [h] with x hx using by simp [hx]

lemma eLorentzNorm_eq_zero_of_ae_zero {f : α → ε} (h : f =ᵐ[μ] 0) :
    eLorentzNorm f p q μ = 0 :=
  eLorentzNorm_zero_of_ae_enorm_zero' (aestronglyMeasurable_zero.congr h.symm) <| by
    filter_upwards [h] with x hx using by simp [hx]

@[to_fun (attr := simp) eLorentzNorm_fun_zero]
lemma eLorentzNorm_zero : eLorentzNorm (0 : α → ε) p q μ = 0 :=
  eLorentzNorm_eq_zero_of_ae_zero EventuallyEq.rfl

end ESeminormedAddMonoid

section ENormedAddMonoid

variable {ε : Type*} [TopologicalSpace ε] [ENormedAddMonoid ε]

lemma eLorentzNorm_zero_of_ae_enorm_zero {f : α → ε} (h : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0) :
    eLorentzNorm f p q μ = 0 :=
  eLorentzNorm_eq_zero_of_ae_zero <| by
    filter_upwards [h] with x hx using (ENormedAddMonoid.enorm_eq_zero (f x)).mp hx

theorem ae_eq_zero_of_eLorentzNorm'_eq_zero {f : α → ε} (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞)
    (q_ne_zero : q ≠ 0) (h : eLorentzNorm' f p q μ = 0) :
    f =ᵐ[μ] 0 := by
  rw [eLorentzNorm', mul_eq_zero, eLpNorm_eq_zero_iff q_ne_zero] at h
  contrapose! h
  constructor
  · simp [p_ne_zero]
  rw [withDensity_ae_eq (by fun_prop) (by simp)]
  simp_rw [← Measure.measure_support_eq_zero_iff]
  simp only [ENNReal.toReal_inv, Function.support_mul, Function.support_ofNNReal]
  rw [Function.support_rpow_of_pos (inv_pos.mpr (ENNReal.toReal_pos p_ne_zero p_ne_top))]
  have : (fun x : ℝ≥0 ↦ distribution f x μ) = (distribution f · μ) ∘ ENNReal.ofNNReal := rfl
  rw [this, Function.support_comp_eq_preimage, support_distribution, ENNReal.ofNNReal_preimage,
      Set.sdiff_singleton_eq_self (by simp), ENNReal.toNNReal_Iio]
  split_ifs with h'
  · simp only [Set.inter_univ, ne_eq]
    rw [NNReal.volume_Ioi]
    simp
  · rw [Set.Ioi_inter_Iio, NNReal.volume_Ioo]
    simp only [ENNReal.coe_zero, tsub_zero, ENNReal.coe_eq_zero, ne_eq]
    rw [ENNReal.toNNReal_eq_zero_iff]
    simp only [eLpNormEssSup_eq_zero_iff, not_or]
    use h

theorem eLorentzNorm'_eq_zero_iff {f : α → ε}
    (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞) (q_ne_zero : q ≠ 0) :
    eLorentzNorm' f p q μ = 0 ↔ f =ᵐ[μ] 0 :=
  ⟨ae_eq_zero_of_eLorentzNorm'_eq_zero p_ne_zero p_ne_top q_ne_zero,
    eLorentzNorm'_eq_zero_of_ae_zero p_ne_zero p_ne_top⟩

theorem eLorentzNorm_eq_zero_iff {f : α → ε}
    (p_ne_zero : p ≠ 0) (q_ne_zero : q ≠ 0) :
    eLorentzNorm f p q μ = 0 ↔ f =ᵐ[μ] 0 := by
  refine ⟨fun h ↦ ?_, eLorentzNorm_eq_zero_of_ae_zero⟩
  have hf := aestronglyMeasurable_of_eLorentzNorm_ne_top (h ▸ ENNReal.zero_ne_top)
  simp only [eLorentzNorm, hf, p_ne_zero, q_ne_zero, ↓reduceIte] at h
  split_ifs at h with p_top
  · exact eLpNormEssSup_eq_zero_iff.mp h
  · simpa using h
  · exact ae_eq_zero_of_eLorentzNorm'_eq_zero p_ne_zero p_top q_ne_zero h

end ENormedAddMonoid

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] in
lemma eLorentzNorm_eq_eLpNorm {f : α → ε} (hf : AEStronglyMeasurable f μ) :
    eLorentzNorm f p p μ = eLpNorm f p μ := by
  by_cases p_zero : p = 0
  · simp [p_zero, hf]
  by_cases p_eq_top : p = ∞
  · simp [p_eq_top, hf]
  have p_eq : p = .ofReal p.toReal := by simp [p_eq_top]
  simp only [eLorentzNorm, eLorentzNorm', hf, p_zero, ↓reduceIte, p_eq_top]
  calc _
    _ = (ENNReal.ofReal p.toReal * ∫⁻ t in Set.Ioi (0 : ℝ), distribution f (.ofReal t) μ *
          ENNReal.ofReal t ^ (p.toReal - 1)) ^ p⁻¹.toReal := by
        rw [← p_eq, eLpNorm_eq_eLpNorm' p_zero p_eq_top (by fun_prop),
          eLpNorm'_eq_lintegral_enorm, ENNReal.mul_rpow_of_nonneg,
          lintegral_withDensity_eq_lintegral_mul_non_measurable]
        · simp only [ENNReal.toReal_inv, enorm_eq_self, one_div]
          congr 2
          simp only [Pi.mul_apply]
          rw [lintegral_nnreal_eq_lintegral_Ioi_ofReal
            (f := fun x ↦ x⁻¹ * (x * distribution f x μ ^ p.toReal⁻¹) ^ p.toReal)]
          apply setLIntegral_congr_fun measurableSet_Ioi
          intro t ht
          dsimp only
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by simp), ← mul_assoc, ← ENNReal.rpow_neg_one,
              ← ENNReal.rpow_add _ _ (by simpa) (by simp), mul_comm]
          congr 2
          · rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨p_zero, p_eq_top⟩),
              ENNReal.rpow_one]
          · exact neg_add_eq_sub 1 p.toReal
        · exact Measurable.inv measurable_coe_nnreal_ennreal
        · filter_upwards [Measure.ae_ne volume 0] with x hx
          simpa [pos_iff_ne_zero] using hx
        · simp
    _ = (ENNReal.ofReal p.toReal * ∫⁻ t in Set.Ioi (0 : ℝ), distribution f (.ofReal t) μ *
          ENNReal.ofReal (t ^ (p.toReal - 1))) ^ p.toReal⁻¹ := by
        rw [ENNReal.toReal_inv]
        congr 2
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro t ht
        simp [ENNReal.ofReal_rpow_of_pos ht]
    _ = eLpNorm f (.ofReal p.toReal) μ :=
        (eLpNorm_eq_distribution hf (ENNReal.toReal_pos p_zero p_eq_top)).symm
    _ = eLpNorm f p μ := by rw [← p_eq]

variable {ε' : Type*} [TopologicalSpace ε'] [ContinuousENorm ε'] in
lemma memLorentz_iff_memLp {f : α → ε'} : MemLorentz f p p μ ↔ MemLp f p μ :=
  ⟨fun h ↦ (eLorentzNorm_eq_eLpNorm h.aestronglyMeasurable).symm.trans_lt h,
    fun h ↦ (eLorentzNorm_eq_eLpNorm h.aestronglyMeasurable).trans_lt h⟩

section Indicator

variable {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {a : ε} {s : Set α}

lemma eLorentzNorm'_indicator_const (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞)
    (q_ne_zero : q ≠ 0) (q_ne_top : q ≠ ∞) :
    eLorentzNorm' (s.indicator fun _ ↦ a) p q μ
      = ‖a‖ₑ * (p / q) ^ q.toReal⁻¹ * μ s ^ p.toReal⁻¹ := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos p_ne_zero p_ne_top
  have hq : 0 < q.toReal := ENNReal.toReal_pos q_ne_zero q_ne_top
  set S : Set ℝ≥0 := ENNReal.ofNNReal ⁻¹' Set.Iio ‖a‖ₑ
  have hS : MeasurableSet S := measurable_coe_nnreal_ennreal measurableSet_Iio
  have hd (t : ℝ≥0∞) : distribution (s.indicator fun _ ↦ a) t μ
      = (Set.Iio ‖a‖ₑ).indicator (fun _ ↦ μ s) t :=
    distribution_indicator_const
  have h_eq : (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * distribution (s.indicator fun _ ↦ a) t μ ^ p⁻¹.toReal)
      = μ s ^ p.toReal⁻¹ • S.indicator (fun t ↦ (t : ℝ≥0∞)) := by
    ext t
    by_cases ht : (t : ℝ≥0∞) < ‖a‖ₑ
    · simp [hd, ht, S, mul_comm]
    · simp [hd, ht, S, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)]
  have h_int : ∫⁻ t : ℝ≥0, S.indicator (fun t ↦ (t : ℝ≥0∞)) t ^ q.toReal
      ∂(volume.withDensity (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹)) = ‖a‖ₑ ^ q.toReal / q := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop)]
    calc _
      _ = ∫⁻ t in S, (t : ℝ≥0∞) ^ (q.toReal - 1) := by
        rw [← lintegral_indicator hS]
        apply lintegral_congr_ae
        filter_upwards [Measure.ae_ne volume 0] with t ht
        by_cases htS : t ∈ S
        · simp only [Pi.mul_apply, Set.indicator_of_mem htS]
          rw [ENNReal.rpow_sub _ _ (by simpa) (by simp), ENNReal.rpow_one, ENNReal.div_eq_inv_mul]
        · simp [Set.indicator_of_notMem htS, ENNReal.zero_rpow_of_pos hq]
      _ = ∫⁻ t in Set.Iio ‖a‖ₑ, t ^ (q.toReal - 1) :=
        (setLIntegral_ennreal_eq_setLintegral_of_nnreal
          (f := fun t ↦ t ^ (q.toReal - 1)) measurableSet_Iio).symm
      _ = _ := by
        rw [setLIntegral_Iio_rpow (by linarith), sub_add_cancel, ENNReal.ofReal_toReal q_ne_top]
  rw [eLorentzNorm', h_eq, eLpNorm_const_smul''' (by fun_prop),
    eLpNorm_eq_lintegral_rpow_enorm_toReal q_ne_zero q_ne_top (by fun_prop)]
  simp only [enorm_eq_self]
  rw [h_int, ENNReal.div_rpow_of_nonneg _ _ (by positivity), one_div,
    ENNReal.rpow_rpow_inv hq.ne', ENNReal.div_rpow_of_nonneg _ _ (by positivity),
    ENNReal.toReal_inv]
  simp only [div_eq_mul_inv]
  ring

lemma eLorentzNorm'_indicator_const_exponent_one_right (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞) :
    eLorentzNorm' (s.indicator fun _ ↦ a) p 1 μ = p * (‖a‖ₑ * μ s ^ p⁻¹.toReal) := by
  rw [eLorentzNorm'_indicator_const p_ne_zero p_ne_top one_ne_zero ENNReal.one_ne_top]
  simp only [div_one, ENNReal.toReal_one, inv_one, ENNReal.rpow_one, ENNReal.toReal_inv]
  ring

/-- The Lorentz seminorm of `s.indicator fun _ ↦ a`, for all exponents `p` and `q`. -/
lemma eLorentzNorm_indicator_const_eq_ite₀ (hs : NullMeasurableSet s μ) :
    eLorentzNorm (s.indicator fun _ ↦ a) p q μ
      = if p = 0 then 0
        else if q = 0 then 0
        else if p = ∞ then
          (if μ s = 0 then 0 else if q = ∞ then ‖a‖ₑ else ∞ * ‖a‖ₑ)
        else if q = ∞ then
          ‖a‖ₑ * μ s ^ p.toReal⁻¹
        else
          ‖a‖ₑ * (p / q) ^ q.toReal⁻¹ * μ s ^ p.toReal⁻¹ := by
  have hf : AEStronglyMeasurable (s.indicator fun _ ↦ a) μ :=
    aestronglyMeasurable_const.indicator₀ hs
  rw [eLorentzNorm, ite_eq_left hf]
  split_ifs with h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  all_goals try rfl
  · exact eLpNormEssSup_indicator_const_eq' h₄
  · exact eLpNormEssSup_indicator_const_eq s a h₄
  · simp [eLpNormEssSup_indicator_const_eq' h₅]
  · rw [eLpNormEssSup_indicator_const_eq s a h₅]
  · simp [h₆]
  · have hp : 0 < p.toReal⁻¹ := by positivity [ENNReal.toReal_pos h₀ h₁]
    rw [h₇, eLorentzNorm'_exponent_top_right]
    calc _
      _ = ⨆ (t : ℝ≥0) (_ : (t : ℝ≥0∞) < ‖a‖ₑ), t * μ s ^ p.toReal⁻¹ := by
        refine iSup_congr fun t ↦ ?_
        have hd : distribution (s.indicator fun _ ↦ a) t μ
            = (Set.Iio ‖a‖ₑ).indicator (fun _ ↦ μ s) t :=
          distribution_indicator_const
        by_cases ht : (t : ℝ≥0∞) < ‖a‖ₑ <;> simp [hd, ht, hp]
      _ = ‖a‖ₑ * μ s ^ p.toReal⁻¹ := by
        simp_rw [← ENNReal.iSup_mul]
        congr
        exact le_antisymm (iSup₂_le fun t ht ↦ ht.le)
          (ENNReal.le_of_forall_nnreal_lt fun r hr ↦ le_iSup₂_of_le r hr le_rfl)
  · exact eLorentzNorm'_indicator_const h₀ h₁ h₆ h₇

/-- The Lorentz seminorm of `s.indicator fun _ ↦ a`, for all exponents `p` and `q`. -/
lemma eLorentzNorm_indicator_const_eq_ite (hs : MeasurableSet s) :
    eLorentzNorm (s.indicator fun _ ↦ a) p q μ
      = if p = 0 then 0
        else if q = 0 then 0
        else if p = ∞ then
          (if μ s = 0 then 0 else if q = ∞ then ‖a‖ₑ else ∞ * ‖a‖ₑ)
        else if q = ∞ then
          ‖a‖ₑ * μ s ^ p.toReal⁻¹
        else
          ‖a‖ₑ * (p / q) ^ q.toReal⁻¹ * μ s ^ p.toReal⁻¹ :=
  eLorentzNorm_indicator_const_eq_ite₀ hs.nullMeasurableSet

lemma eLorentzNorm_indicator_const₀ (hs : NullMeasurableSet s μ)
    (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞) (q_ne_zero : q ≠ 0) (q_ne_top : q ≠ ∞) :
    eLorentzNorm (s.indicator fun _ ↦ a) p q μ
      = ‖a‖ₑ * (p / q) ^ q.toReal⁻¹ * μ s ^ p.toReal⁻¹ := by
  simp [eLorentzNorm_indicator_const_eq_ite₀ hs, p_ne_zero, p_ne_top, q_ne_zero, q_ne_top]

lemma eLorentzNorm_indicator_const (hs : MeasurableSet s)
    (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞) (q_ne_zero : q ≠ 0) (q_ne_top : q ≠ ∞) :
    eLorentzNorm (s.indicator fun _ ↦ a) p q μ
      = ‖a‖ₑ * (p / q) ^ q.toReal⁻¹ * μ s ^ p.toReal⁻¹ :=
  eLorentzNorm_indicator_const₀ hs.nullMeasurableSet p_ne_zero p_ne_top q_ne_zero q_ne_top

lemma eLorentzNorm_indicator_const_exponent_top_right₀ (hs : NullMeasurableSet s μ)
    (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞) :
    eLorentzNorm (s.indicator fun _ ↦ a) p ∞ μ = ‖a‖ₑ * μ s ^ p.toReal⁻¹ := by
  simp [eLorentzNorm_indicator_const_eq_ite₀ hs, p_ne_zero, p_ne_top]

lemma eLorentzNorm_indicator_const_exponent_top_right (hs : MeasurableSet s)
    (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞) :
    eLorentzNorm (s.indicator fun _ ↦ a) p ∞ μ = ‖a‖ₑ * μ s ^ p.toReal⁻¹ :=
  eLorentzNorm_indicator_const_exponent_top_right₀ hs.nullMeasurableSet p_ne_zero p_ne_top

end Indicator

end MeasureTheory
