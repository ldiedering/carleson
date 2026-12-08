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

variable {α ε ε' E F G : Type*} {m m0 : MeasurableSpace α} {p q : ℝ≥0∞} {μ : Measure α} [ENorm ε]
  [ENorm ε'] [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

namespace MeasureTheory

section Zero

variable [TopologicalSpace ε] {f : α → ε}

@[simp]
theorem memLorentz_exponent_zero_iff_aestronglyMeasurable :
    MemLorentz f 0 q μ ↔ AEStronglyMeasurable f μ :=
  ⟨MemLorentz.aestronglyMeasurable, fun hf ↦ by simp [memLorentz_iff, hf]⟩

@[simp]
theorem memLorentz_exponent_zero_right_iff_aestronglyMeasurable :
    MemLorentz f p 0 μ ↔ AEStronglyMeasurable f μ :=
  ⟨MemLorentz.aestronglyMeasurable, fun hf ↦ by simp [memLorentz_iff, hf]⟩

@[simp]
theorem eLorentzNorm_measure_zero : eLorentzNorm f p q (0 : Measure α) = 0 := by
  have hf : AEStronglyMeasurable f (0 : Measure α) := aestronglyMeasurable_zero_measure f
  by_cases p_zero : p = 0
  · simp [p_zero, hf]
  by_cases p_top : p = ∞
  · simp [eLorentzNorm, hf, p_top]
  have hp : 0 < p.toReal⁻¹ := inv_pos.mpr (ENNReal.toReal_pos p_zero p_top)
  simp [eLorentzNorm_eq_eLorentzNorm' p_zero p_top hf, eLorentzNorm', distribution,
    ENNReal.zero_rpow_of_pos hp]

@[simp]
theorem memLorentz_measure_zero : MemLorentz f p q (0 : Measure α) := by
  simp [memLorentz_iff]

end Zero

section Congruence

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

/-- The Lorentz seminorm only depends on the measurability of a function and on its distribution
function. -/
theorem eLorentzNorm_congr_distribution [TopologicalSpace ε] [TopologicalSpace ε'] {β : Type*}
    {mβ : MeasurableSpace β} {f : α → ε} {g : β → ε'} {ν : Measure β}
    (hfg : AEStronglyMeasurable f μ ↔ AEStronglyMeasurable g ν)
    (hd : ∀ t, distribution f t μ = distribution g t ν) :
    eLorentzNorm f p q μ = eLorentzNorm g p q ν := by
  have hess : eLpNormEssSup f μ = eLpNormEssSup g ν := by
    simp only [eLpNormEssSup_eq_sInf_distribution, hd]
  by_cases hf : AEStronglyMeasurable f μ
  · simp only [eLorentzNorm, eLorentzNorm', hf, hfg.mp hf, hd, hess, ↓reduceIte]
  · rw [eLorentzNorm_of_not_aestronglyMeasurable hf,
      eLorentzNorm_of_not_aestronglyMeasurable (mt hfg.mpr hf)]

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] in
@[simp]
theorem eLorentzNorm_enorm (f : α → ε) (hf : AEStronglyMeasurable f μ) :
    eLorentzNorm (fun x ↦ ‖f x‖ₑ) p q μ = eLorentzNorm f p q μ :=
  eLorentzNorm_congr_enorm_ae hf.enorm.aestronglyMeasurable hf <|
    Eventually.of_forall fun _ => enorm_enorm _

theorem eLorentzNorm_mono_nnnorm_ae {f : α → F} {g : α → G} (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖₊ ≤ ‖g x‖₊) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ :=
  eLorentzNorm_mono_enorm_ae hf <| h.mono fun _ hx ↦ ENNReal.coe_le_coe.mpr hx

theorem eLorentzNorm_mono_ae {f : α → F} {g : α → G} (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ :=
  eLorentzNorm_mono_enorm_ae hf (by simpa only [enorm_le_iff_norm_le] using h)

theorem eLorentzNorm_mono_ae_real {f : α → F} {g : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ :=
  eLorentzNorm_mono_ae hf <| h.mono fun _x hx ↦
    hx.trans ((le_abs_self _).trans (Real.norm_eq_abs _).symm.le)

theorem eLorentzNorm_mono_enorm [TopologicalSpace ε] [TopologicalSpace ε'] {f : α → ε}
    {g : α → ε'} (hf : AEStronglyMeasurable f μ) (h : ∀ x, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ :=
  eLorentzNorm_mono_enorm_ae hf (Eventually.of_forall h)

theorem eLorentzNorm_mono_nnnorm {f : α → F} {g : α → G} (hf : AEStronglyMeasurable f μ)
    (h : ∀ x, ‖f x‖₊ ≤ ‖g x‖₊) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ :=
  eLorentzNorm_mono_nnnorm_ae hf (Eventually.of_forall h)

theorem eLorentzNorm_mono {f : α → F} {g : α → G} (hf : AEStronglyMeasurable f μ)
    (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ :=
  eLorentzNorm_mono_ae hf (Eventually.of_forall h)

theorem eLorentzNorm_mono_real {f : α → F} {g : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : ∀ x, ‖f x‖ ≤ g x) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ :=
  eLorentzNorm_mono_ae_real hf (Eventually.of_forall h)

theorem eLorentzNorm_congr_nnnorm_ae {f : α → F} {g : α → G} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hfg : ∀ᵐ x ∂μ, ‖f x‖₊ = ‖g x‖₊) :
    eLorentzNorm f p q μ = eLorentzNorm g p q μ :=
  le_antisymm (eLorentzNorm_mono_nnnorm_ae hf <| EventuallyEq.le hfg)
    (eLorentzNorm_mono_nnnorm_ae hg (EventuallyEq.symm hfg).le)

theorem eLorentzNorm_congr_norm_ae {f : α → F} {g : α → G} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hfg : ∀ᵐ x ∂μ, ‖f x‖ = ‖g x‖) :
    eLorentzNorm f p q μ = eLorentzNorm g p q μ :=
  eLorentzNorm_congr_nnnorm_ae hf hg <| hfg.mono fun _x hx ↦ NNReal.eq hx

@[simp]
theorem eLorentzNorm_norm (f : α → F) (hf : AEStronglyMeasurable f μ) :
    eLorentzNorm (fun x ↦ ‖f x‖) p q μ = eLorentzNorm f p q μ :=
  eLorentzNorm_congr_norm_ae hf.norm hf <| Eventually.of_forall fun _ ↦ norm_norm _

end Congruence

section MemLorentz

theorem memLorentz_congr_ae [TopologicalSpace ε] {f g : α → ε} (hfg : f =ᵐ[μ] g) :
    MemLorentz f p q μ ↔ MemLorentz g p q μ := by
  rw [memLorentz_iff, memLorentz_iff, eLorentzNorm_congr_ae hfg]

theorem MemLorentz.ae_eq [TopologicalSpace ε] {f g : α → ε} (hfg : f =ᵐ[μ] g)
    (hf : MemLorentz f p q μ) : MemLorentz g p q μ :=
  (memLorentz_congr_ae hfg).1 hf

theorem MemLorentz.of_le_enorm [TopologicalSpace ε] [TopologicalSpace ε'] {f : α → ε}
    {g : α → ε'} (hg : MemLorentz g p q μ) (hf : AEStronglyMeasurable f μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) : MemLorentz f p q μ :=
  (eLorentzNorm_mono_enorm_ae hf hfg).trans_lt hg

theorem MemLorentz.of_le {f : α → E} {g : α → F} (hg : MemLorentz g p q μ)
    (hf : AEStronglyMeasurable f μ) (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) : MemLorentz f p q μ :=
  (eLorentzNorm_mono_ae hf hfg).trans_lt hg

alias MemLorentz.mono := MemLorentz.of_le

theorem MemLorentz.mono'_enorm [TopologicalSpace ε] {f : α → ε} {g : α → ℝ≥0∞}
    (hg : MemLorentz g p q μ) (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ a ∂μ, ‖f a‖ₑ ≤ g a) :
    MemLorentz f p q μ :=
  hg.of_le_enorm hf <| h.mono fun _x hx ↦ le_trans hx le_rfl

theorem MemLorentz.mono' {f : α → E} {g : α → ℝ} (hg : MemLorentz g p q μ)
    (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ a ∂μ, ‖f a‖ ≤ g a) : MemLorentz f p q μ :=
  hg.of_le hf <| h.mono fun _x hx ↦ le_trans hx (le_abs_self _)

theorem MemLorentz.congr_enorm [TopologicalSpace ε] [TopologicalSpace ε'] {f : α → ε}
    {g : α → ε'} (hf : MemLorentz f p q μ) (hg : AEStronglyMeasurable g μ)
    (h : ∀ᵐ a ∂μ, ‖f a‖ₑ = ‖g a‖ₑ) : MemLorentz g p q μ :=
  hf.of_le_enorm hg <| EventuallyEq.le <| EventuallyEq.symm h

theorem MemLorentz.congr_norm {f : α → E} {g : α → F} (hf : MemLorentz f p q μ)
    (hg : AEStronglyMeasurable g μ) (h : ∀ᵐ a ∂μ, ‖f a‖ = ‖g a‖) : MemLorentz g p q μ :=
  hf.mono hg <| EventuallyEq.le <| EventuallyEq.symm h

theorem memLorentz_congr_enorm [TopologicalSpace ε] [TopologicalSpace ε'] {f : α → ε}
    {g : α → ε'} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (h : ∀ᵐ a ∂μ, ‖f a‖ₑ = ‖g a‖ₑ) :
    MemLorentz f p q μ ↔ MemLorentz g p q μ :=
  ⟨fun h2f ↦ h2f.congr_enorm hg h, fun h2g ↦ h2g.congr_enorm hf <| EventuallyEq.symm h⟩

theorem memLorentz_congr_norm {f : α → E} {g : α → F} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (h : ∀ᵐ a ∂μ, ‖f a‖ = ‖g a‖) :
    MemLorentz f p q μ ↔ MemLorentz g p q μ :=
  ⟨fun h2f ↦ h2f.congr_norm hg h, fun h2g ↦ h2g.congr_norm hf <| EventuallyEq.symm h⟩

theorem MemLorentz.enorm {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}
    (h : MemLorentz f p q μ) : MemLorentz (‖f ·‖ₑ) p q μ := by
  rw [memLorentz_iff, eLorentzNorm_enorm _ h.aestronglyMeasurable]
  exact h

theorem MemLorentz.norm {f : α → E} (h : MemLorentz f p q μ) :
    MemLorentz (fun x ↦ ‖f x‖) p q μ :=
  h.of_le h.aestronglyMeasurable.norm (Eventually.of_forall fun x ↦ by simp)

theorem memLorentz_enorm_iff {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}
    (hf : AEStronglyMeasurable f μ) :
    MemLorentz (‖f ·‖ₑ) p q μ ↔ MemLorentz f p q μ :=
  ⟨fun h ↦ by rw [memLorentz_iff, ← eLorentzNorm_enorm _ hf]; exact h, fun h ↦ h.enorm⟩

theorem memLorentz_norm_iff {f : α → E} (hf : AEStronglyMeasurable f μ) :
    MemLorentz (fun x ↦ ‖f x‖) p q μ ↔ MemLorentz f p q μ :=
  ⟨fun h ↦ by rw [memLorentz_iff, ← eLorentzNorm_norm _ hf]; exact h, fun h ↦ h.norm⟩

theorem memLorentz_top_of_bound_enorm [TopologicalSpace ε] {f : α → ε}
    (hf : AEStronglyMeasurable f μ) (C : ℝ≥0) (hfC : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ C) :
    MemLorentz f ∞ ∞ μ := by
  rw [memLorentz_iff, eLorentzNorm_exponent_top_top hf]
  exact eLpNormEssSup_lt_top_of_ae_enorm_bound hfC

theorem memLorentz_top_of_bound {f : α → E} (hf : AEStronglyMeasurable f μ) (C : ℝ)
    (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : MemLorentz f ∞ ∞ μ := by
  rw [memLorentz_iff, eLorentzNorm_exponent_top_top hf]
  exact eLpNormEssSup_lt_top_of_ae_bound hfC

end MemLorentz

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

@[to_fun (attr := simp)]
lemma MemLorentz.zero : MemLorentz (0 : α → ε) p q μ := by
  simp [memLorentz_iff]

@[simp]
lemma eLorentzNorm_of_isEmpty [IsEmpty α] (f : α → ε) (p q : ℝ≥0∞) :
    eLorentzNorm f p q μ = 0 := by
  simp [Subsingleton.elim f 0]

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

section Neg

@[simp]
theorem eLorentzNorm_neg (f : α → F) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm (-f) p q μ = eLorentzNorm f p q μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact eLorentzNorm_congr_enorm_ae hf.neg hf (Eventually.of_forall fun _ ↦ by simp)
  have hf' : ¬ AEStronglyMeasurable (-f) μ := fun h ↦ hf (by simpa using h.neg)
  rw [eLorentzNorm_of_not_aestronglyMeasurable hf', eLorentzNorm_of_not_aestronglyMeasurable hf]

lemma eLorentzNorm_sub_comm (f g : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm (f - g) p q μ = eLorentzNorm (g - f) p q μ := by
  simp [← eLorentzNorm_neg (f - g)]

theorem MemLorentz.neg {f : α → E} (hf : MemLorentz f p q μ) : MemLorentz (-f) p q μ := by
  simpa [memLorentz_iff, eLorentzNorm_neg]

theorem memLorentz_neg_iff {f : α → E} : MemLorentz (-f) p q μ ↔ MemLorentz f p q μ :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, MemLorentz.neg⟩

end Neg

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

lemma eLorentzNorm_indicator_eq_eLorentzNorm_restrict {f : α → ε} (hs : NullMeasurableSet s μ) :
    eLorentzNorm (s.indicator f) p q μ = eLorentzNorm f p q (μ.restrict s) := by
  refine eLorentzNorm_congr_distribution (aestronglyMeasurable_indicator_iff₀ hs) fun t ↦ ?_
  rw [distribution_indicator_eq, distribution, Measure.restrict_apply₀' hs, Set.inter_comm]
  rfl

lemma eLorentzNorm_indicator_le (f : α → ε) (hs : NullMeasurableSet s μ) :
    eLorentzNorm (s.indicator f) p q μ ≤ eLorentzNorm f p q μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · apply eLorentzNorm_mono_enorm (hf.indicator₀ hs)
    simp_rw [enorm_indicator_eq_indicator_enorm]
    exact s.indicator_le_self _
  · rw [eLorentzNorm_of_not_aestronglyMeasurable hf]
    exact le_top

lemma MemLorentz.indicator {f : α → ε} (hs : NullMeasurableSet s μ) (hf : MemLorentz f p q μ) :
    MemLorentz (s.indicator f) p q μ :=
  (eLorentzNorm_indicator_le f hs).trans_lt hf

lemma memLorentz_indicator_iff_restrict {f : α → ε} (hs : NullMeasurableSet s μ) :
    MemLorentz (s.indicator f) p q μ ↔ MemLorentz f p q (μ.restrict s) := by
  rw [memLorentz_iff, memLorentz_iff, eLorentzNorm_indicator_eq_eLorentzNorm_restrict hs]

end Indicator

section Const

variable {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]

lemma eLorentzNorm_const (a : ε) (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞) (q_ne_zero : q ≠ 0)
    (q_ne_top : q ≠ ∞) :
    eLorentzNorm (fun _ : α ↦ a) p q μ
      = ‖a‖ₑ * (p / q) ^ q.toReal⁻¹ * μ Set.univ ^ p.toReal⁻¹ := by
  rw [← Set.indicator_univ (fun _ : α ↦ a),
    eLorentzNorm_indicator_const MeasurableSet.univ p_ne_zero p_ne_top q_ne_zero q_ne_top]

lemma eLorentzNorm_const_exponent_top_right (a : ε) (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞) :
    eLorentzNorm (fun _ : α ↦ a) p ∞ μ = ‖a‖ₑ * μ Set.univ ^ p.toReal⁻¹ := by
  rw [← Set.indicator_univ (fun _ : α ↦ a),
    eLorentzNorm_indicator_const_exponent_top_right MeasurableSet.univ p_ne_zero p_ne_top]

lemma memLorentz_const_enorm {a : ε} (ha : ‖a‖ₑ ≠ ∞) [IsFiniteMeasure μ] (p_ne_top : p ≠ ∞) :
    MemLorentz (fun _ : α ↦ a) p q μ := by
  rw [memLorentz_iff, ← Set.indicator_univ (fun _ : α ↦ a),
    eLorentzNorm_indicator_const_eq_ite MeasurableSet.univ]
  split_ifs with h₀ h₁ h₂
  · exact ENNReal.zero_lt_top
  · exact ENNReal.zero_lt_top
  · have : 0 ≤ p.toReal⁻¹ := by positivity
    finiteness
  · have : 0 ≤ p.toReal⁻¹ := by positivity
    have : 0 ≤ q.toReal⁻¹ := by positivity
    have : p / q ≠ ∞ := ENNReal.div_ne_top p_ne_top h₁
    finiteness

lemma memLorentz_top_const_enorm {a : ε} (ha : ‖a‖ₑ ≠ ∞) :
    MemLorentz (fun _ : α ↦ a) ∞ ∞ μ :=
  memLorentz_top_of_bound_enorm aestronglyMeasurable_const ‖a‖ₑ.toNNReal
    (Eventually.of_forall fun _ ↦ by simp [ENNReal.coe_toNNReal ha])

lemma memLorentz_const (c : E) [IsFiniteMeasure μ] (p_ne_top : p ≠ ∞) :
    MemLorentz (fun _ : α ↦ c) p q μ :=
  memLorentz_const_enorm enorm_ne_top p_ne_top

lemma memLorentz_top_const (c : E) : MemLorentz (fun _ : α ↦ c) ∞ ∞ μ :=
  memLorentz_top_const_enorm enorm_ne_top

lemma memLorentz_indicator_const {s : Set α} (hs : NullMeasurableSet s μ) (c : E)
    (hμsc : c = 0 ∨ μ s ≠ ∞) (p_ne_top : p ≠ ∞) :
    MemLorentz (s.indicator fun _ ↦ c) p q μ := by
  rw [memLorentz_indicator_iff_restrict hs]
  obtain rfl | hμ := hμsc
  · exact MemLorentz.fun_zero
  · have := Fact.mk hμ.lt_top
    exact memLorentz_const c p_ne_top

lemma eLorentzNorm_le_of_ae_enorm_bound {f : α → ε} {C : ℝ≥0∞} (hf : AEStronglyMeasurable f μ)
    (hfC : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ C) (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞) (q_ne_zero : q ≠ 0)
    (q_ne_top : q ≠ ∞) :
    eLorentzNorm f p q μ ≤ C * (p / q) ^ q.toReal⁻¹ * μ Set.univ ^ p.toReal⁻¹ := by
  refine (eLorentzNorm_mono_enorm_ae (g := fun _ : α ↦ C) hf (by simpa using hfC)).trans_eq ?_
  rw [eLorentzNorm_const C p_ne_zero p_ne_top q_ne_zero q_ne_top, enorm_eq_self]

lemma MemLorentz.of_enorm_bound [IsFiniteMeasure μ] {f : α → ε} (hf : AEStronglyMeasurable f μ)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hfC : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ C) (p_ne_top : p ≠ ∞) :
    MemLorentz f p q μ :=
  (memLorentz_const_enorm (a := C) (by simpa) p_ne_top).of_le_enorm hf (by simpa using hfC)

lemma MemLorentz.of_bound [IsFiniteMeasure μ] {f : α → E} (hf : AEStronglyMeasurable f μ) (C : ℝ)
    (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (p_ne_top : p ≠ ∞) : MemLorentz f p q μ :=
  (memLorentz_const C p_ne_top).of_le hf (hfC.mono fun _x hx ↦ le_trans hx (le_abs_self _))

end Const

section EnormRpow

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]

theorem eLorentzNorm_enorm_rpow (f : α → ε) (hf : AEStronglyMeasurable f μ) {r : ℝ} (hr : 0 < r) :
    eLorentzNorm (‖f ·‖ₑ ^ r) p q μ
      = eLorentzNorm f (p * ENNReal.ofReal r) (q * ENNReal.ofReal r) μ ^ r := by
  have hg : AEStronglyMeasurable (‖f ·‖ₑ ^ r) μ := by fun_prop
  have hR0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  have hRtop : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  have hd (t : ℝ≥0∞) : distribution (‖f ·‖ₑ ^ r) t μ = distribution f (t ^ r⁻¹) μ :=
    distribution_enorm_rpow f hr
  by_cases p_zero : p = 0
  · simp [p_zero, hf, hg, ENNReal.zero_rpow_of_pos hr]
  by_cases q_zero : q = 0
  · simp [q_zero, hf, hg, ENNReal.zero_rpow_of_pos hr]
  have hqR0 : q * ENNReal.ofReal r ≠ 0 := mul_ne_zero q_zero hR0
  by_cases p_top : p = ∞
  · have hess : eLpNormEssSup (‖f ·‖ₑ ^ r) μ = eLpNormEssSup f μ ^ r := by
      simp only [eLpNormEssSup_eq_essSup_enorm, enorm_eq_self]
      have h_rpow_mono := ENNReal.strictMono_rpow_of_pos hr
      have h_rpow_surj := (ENNReal.rpow_left_bijective hr.ne.symm).2
      let iso := h_rpow_mono.orderIsoOfSurjective _ h_rpow_surj
      exact (iso.essSup_apply (fun x ↦ ‖f x‖ₑ) μ).symm
    have hpR : p * ENNReal.ofReal r = ∞ := by rw [p_top, ENNReal.top_mul hR0]
    rw [hpR]
    by_cases q_top : q = ∞
    · rw [p_top, q_top, ENNReal.top_mul hR0, eLorentzNorm_exponent_top_top hg,
        eLorentzNorm_exponent_top_top hf, hess]
    have hqRtop : q * ENNReal.ofReal r ≠ ∞ := ENNReal.mul_ne_top q_top hRtop
    simp only [eLorentzNorm, hf, hg, p_top, q_zero, q_top, hqR0, hqRtop, hess, ↓reduceIte,
      ENNReal.top_ne_zero]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.top_rpow_of_pos hr]
  have hpR0 : p * ENNReal.ofReal r ≠ 0 := mul_ne_zero p_zero hR0
  have hpRtop : p * ENNReal.ofReal r ≠ ∞ := ENNReal.mul_ne_top p_top hRtop
  have hpR : (p * ENNReal.ofReal r).toReal = p.toReal * r := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le]
  have hpos : 0 < p.toReal := ENNReal.toReal_pos p_zero p_top
  have hcoe (s : ℝ≥0) : ((s : ℝ≥0∞) ^ r) ^ r⁻¹ = s := ENNReal.rpow_rpow_inv hr.ne' _
  by_cases q_top : q = ∞
  · rw [q_top, ENNReal.top_mul hR0, eLorentzNorm_exponent_top_right hg p_zero p_top,
      eLorentzNorm_exponent_top_right hf hpR0 hpRtop, hpR]
    simp only [hd]
    -- the identity `s * d_f(s) ^ (1 / (p r)) = (s ^ r * d_f(s) ^ (1 / p)) ^ (1 / r)`
    have key (s : ℝ≥0∞) : s * distribution f s μ ^ (p.toReal * r)⁻¹
        = (s ^ r * distribution f s μ ^ p.toReal⁻¹) ^ r⁻¹ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.rpow_rpow_inv hr.ne',
        ← ENNReal.rpow_mul, mul_inv]
    apply le_antisymm
    · refine iSup_le fun t ↦ ?_
      have ht : ((t : ℝ≥0∞) ^ r⁻¹) = ((t ^ r⁻¹ : ℝ≥0) : ℝ≥0∞) :=
        (ENNReal.coe_rpow_of_nonneg _ (by positivity)).symm
      calc (t : ℝ≥0∞) * distribution f ((t : ℝ≥0∞) ^ r⁻¹) μ ^ p.toReal⁻¹
        _ = (((t ^ r⁻¹ : ℝ≥0) : ℝ≥0∞) * distribution f ((t ^ r⁻¹ : ℝ≥0) : ℝ≥0∞) μ
              ^ (p.toReal * r)⁻¹) ^ r := by
          rw [key, ← ht, ENNReal.rpow_inv_rpow hr.ne', ENNReal.rpow_inv_rpow hr.ne']
        _ ≤ _ := ENNReal.rpow_le_rpow (le_iSup (fun s : ℝ≥0 ↦
              (s : ℝ≥0∞) * distribution f s μ ^ (p.toReal * r)⁻¹) _) hr.le
    · rw [← ENNReal.rpow_le_rpow_iff (inv_pos.mpr hr), ENNReal.rpow_rpow_inv hr.ne']
      refine iSup_le fun s ↦ ?_
      rw [key]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      have hs : ((s : ℝ≥0∞) ^ r) = ((s ^ r : ℝ≥0) : ℝ≥0∞) :=
        (ENNReal.coe_rpow_of_nonneg _ hr.le).symm
      calc (s : ℝ≥0∞) ^ r * distribution f s μ ^ p.toReal⁻¹
        _ = ((s ^ r : ℝ≥0) : ℝ≥0∞) * distribution f (((s ^ r : ℝ≥0) : ℝ≥0∞) ^ r⁻¹) μ
              ^ p.toReal⁻¹ := by rw [← hs, hcoe]
        _ ≤ _ := le_iSup (fun t : ℝ≥0 ↦
              (t : ℝ≥0∞) * distribution f ((t : ℝ≥0∞) ^ r⁻¹) μ ^ p.toReal⁻¹) _
  have hqRtop : q * ENNReal.ofReal r ≠ ∞ := ENNReal.mul_ne_top q_top hRtop
  have hqR : (q * ENNReal.ofReal r).toReal = q.toReal * r := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le]
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos q_zero q_top
  rw [eLorentzNorm_eq_lintegral_distribution hg p_zero p_top q_zero q_top,
    eLorentzNorm_eq_lintegral_distribution hf hpR0 hpRtop hqR0 hqRtop, hpR, hqR,
    ← ENNReal.rpow_mul]
  have hexp : (q.toReal * r)⁻¹ * r = q.toReal⁻¹ := by field_simp
  rw [hexp]
  congr 1
  simp only [hd]
  rw [lintegral_nnreal_comp_rpow hr (fun e ↦ e ^ (q.toReal - 1) *
      distribution f (e ^ r⁻¹) μ ^ (q.toReal / p.toReal)), mul_assoc p,
    ← lintegral_const_mul' _ _ hRtop]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ne volume 0] with s hs
  have hs' : (s : ℝ≥0∞) ≠ 0 := by simpa using hs
  rw [hcoe, ← ENNReal.rpow_mul, ← mul_assoc, mul_assoc (ENNReal.ofReal r),
    ← ENNReal.rpow_add _ _ hs' ENNReal.coe_ne_top, mul_div_mul_right _ _ hr.ne', mul_assoc,
    show r - 1 + r * (q.toReal - 1) = q.toReal * r - 1 by ring]

end EnormRpow

end MeasureTheory
