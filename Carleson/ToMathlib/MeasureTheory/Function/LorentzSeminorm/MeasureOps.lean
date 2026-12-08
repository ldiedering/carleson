module

public import Carleson.ToMathlib.MeasureTheory.Function.LorentzSeminorm.Basic
public import Carleson.ToMathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The Lorentz seminorm under operations on the measure

This file contains the behaviour of `eLorentzNorm` under operations on the measure, analogous to
the corresponding results for `eLpNorm` in `Mathlib.MeasureTheory.Function.LpSeminorm.Basic` and
`Mathlib.MeasureTheory.Function.LpSeminorm.Trim`.

All results follow from `eLorentzNorm_congr_distribution` and the corresponding properties of
`distribution`.

## Main results

* `eLorentzNorm_mono_measure`, `MemLorentz.mono_measure`, `MemLorentz.restrict`
* `eLorentzNorm_add_measure_le`: a quasi-triangle inequality in the measure;
  `MemLorentz.add_measure`, `memLorentz_add_measure`
* `eLorentzNorm_smul_measure_of_ne_zero`: `‖f‖_{L^{p,q}(c • μ)} = c ^ (1 / p) * ‖f‖_{L^{p,q}(μ)}`
* `eLorentzNorm_map_measure`, `MeasurableEmbedding.eLorentzNorm_map_measure`,
  `eLorentzNorm_comp_measurePreserving`
* `eLorentzNorm_trim`, `eLorentzNorm_trim_ae`, `memLorentz_of_memLorentz_trim`
-/

-- Upstreaming status: ready, modulo the upstreaming of `LorentzSeminorm.Basic`

public section

noncomputable section

open TopologicalSpace MeasureTheory Filter

open scoped NNReal ENNReal

variable {α β ε ε' : Type*} {m0 : MeasurableSpace α} {mβ : MeasurableSpace β} {p q : ℝ≥0∞}
  {μ ν : Measure α}

namespace MeasureTheory

section MonoMeasure

variable [TopologicalSpace ε] [ENorm ε]

omit [TopologicalSpace ε] in
lemma eLorentzNorm'_mono_measure (f : α → ε) (hμν : ν ≤ μ) :
    eLorentzNorm' f p q ν ≤ eLorentzNorm' f p q μ := by
  rw [eLorentzNorm', eLorentzNorm']
  gcongr
  refine eLpNorm_mono_enorm (by fun_prop) fun t ↦ ?_
  simp only [enorm_eq_self]
  gcongr
  exact distribution_mono_measure hμν

@[gcongr, mono]
theorem eLorentzNorm_mono_measure (f : α → ε) (hμν : ν ≤ μ) :
    eLorentzNorm f p q ν ≤ eLorentzNorm f p q μ := by
  by_cases hf : AEStronglyMeasurable f μ; swap
  · rw [eLorentzNorm_of_not_aestronglyMeasurable hf]
    exact le_top
  have hfν : AEStronglyMeasurable f ν := hf.mono_measure hμν
  have hess := eLpNormEssSup_mono_measure f (Measure.absolutelyContinuous_of_le hμν)
  simp only [eLorentzNorm, hf, hfν, ↓reduceIte]
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact hess
  · gcongr
  · exact eLorentzNorm'_mono_measure f hμν

theorem MemLorentz.mono_measure {f : α → ε} (hμν : ν ≤ μ) (hf : MemLorentz f p q μ) :
    MemLorentz f p q ν :=
  (eLorentzNorm_mono_measure f hμν).trans_lt hf

theorem MemLorentz.restrict (s : Set α) {f : α → ε} (hf : MemLorentz f p q μ) :
    MemLorentz f p q (μ.restrict s) :=
  hf.mono_measure Measure.restrict_le_self

theorem eLorentzNorm_le_add_measure_right (f : α → ε) (μ ν : Measure α) :
    eLorentzNorm f p q μ ≤ eLorentzNorm f p q (μ + ν) :=
  eLorentzNorm_mono_measure f <| Measure.le_add_right <| le_refl _

theorem eLorentzNorm_le_add_measure_left (f : α → ε) (μ ν : Measure α) :
    eLorentzNorm f p q ν ≤ eLorentzNorm f p q (μ + ν) :=
  eLorentzNorm_mono_measure f <| Measure.le_add_left <| le_refl _

theorem MemLorentz.left_of_add_measure {f : α → ε} (h : MemLorentz f p q (μ + ν)) :
    MemLorentz f p q μ :=
  h.mono_measure <| Measure.le_add_right <| le_refl _

theorem MemLorentz.right_of_add_measure {f : α → ε} (h : MemLorentz f p q (μ + ν)) :
    MemLorentz f p q ν :=
  h.mono_measure <| Measure.le_add_left <| le_refl _

end MonoMeasure

section AddMeasure

open ENNReal

variable [TopologicalSpace ε] [ContinuousENorm ε]

omit [TopologicalSpace ε] [ContinuousENorm ε] in
lemma eLorentzNorm'_add_measure_le [ENorm ε] (f : α → ε) (μ ν : Measure α) :
    eLorentzNorm' f p q (μ + ν)
      ≤ LpAddConst p * LpAddConst q * (eLorentzNorm' f p q μ + eLorentzNorm' f p q ν) := by
  simp only [eLorentzNorm']
  rw [← mul_add, ← mul_assoc, mul_comm (LpAddConst _ * _), mul_assoc]
  gcongr
  rw [mul_comm (LpAddConst _), mul_assoc, mul_add,
    ← eLpNorm_const_smul'' (LpAddConst_lt_top _).ne,
    ← eLpNorm_const_smul'' (LpAddConst_lt_top _).ne]
  refine (eLpNorm_add_le' _).trans' (eLpNorm_mono_enorm (by fun_prop) fun t ↦ ?_)
  simp only [ENNReal.toReal_inv, enorm_eq_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    distribution_add_measure]
  rw [← mul_add, ← mul_add, ← mul_assoc, mul_comm (LpAddConst _), mul_assoc]
  gcongr
  exact ENNReal.rpow_add_le_mul_rpow_add_rpow'' _ _

/-- A quasi-triangle inequality for the Lorentz seminorm with respect to the measure.

The constant `LpAddConst p * LpAddConst q` is optimal unless `p < 1` and `q < 1`:
* taking `ν = μ` shows that the constant has to be at least `LpAddConst p`, since
  `eLorentzNorm f p q (2 • μ) = 2 ^ (1 / p) * eLorentzNorm f p q μ`;
* taking `f` equal to `a` on a set of `μ`-measure `m₁` and to `b` on a disjoint set of `ν`-measure
  `m₂` with `a * m₁ ^ (1 / p) = b * m₂ ^ (1 / p)` and `m₂ / m₁ → 0` shows that the constant has to
  be at least `LpAddConst q`.

If both `p < 1` and `q < 1`, the constant is not optimal: e.g. for `p = q < 1`, the sharp constant
is `LpAddConst p`, since `eLorentzNorm f p p = eLpNorm f p`. -/
-- TODO: find and prove the optimal constant in the case `p < 1` and `q < 1`. It is at least
-- `max (LpAddConst p) (LpAddConst q)` and at most `LpAddConst p * LpAddConst q`.
theorem eLorentzNorm_add_measure_le [PseudoMetrizableSpace ε] (f : α → ε) (μ ν : Measure α) :
    eLorentzNorm f p q (μ + ν)
      ≤ LpAddConst p * LpAddConst q * (eLorentzNorm f p q μ + eLorentzNorm f p q ν) := by
  have hC : LpAddConst p * LpAddConst q ≠ 0 :=
    mul_ne_zero (zero_lt_one.trans_le one_le_LpAddConst).ne'
      (zero_lt_one.trans_le one_le_LpAddConst).ne'
  by_cases hμ : AEStronglyMeasurable f μ; swap
  · simp [eLorentzNorm_of_not_aestronglyMeasurable hμ, ENNReal.mul_top hC]
  by_cases hν : AEStronglyMeasurable f ν; swap
  · simp [eLorentzNorm_of_not_aestronglyMeasurable hν, ENNReal.mul_top hC]
  have hess : eLpNormEssSup f (μ + ν)
      ≤ LpAddConst p * LpAddConst q * (eLpNormEssSup f μ + eLpNormEssSup f ν) := by
    rw [eLpNormEssSup_add_measure]
    refine (max_le_add_of_nonneg (by simp) (by simp)).trans ?_
    nth_rw 1 [← one_mul (_ + _)]
    gcongr
    rw [← one_mul 1]
    gcongr <;> exact one_le_LpAddConst
  simp only [eLorentzNorm, hμ, hν, hμ.add_measure hν, ↓reduceIte]
  split_ifs
  · simp
  · simp
  · exact hess
  · rw [← mul_add, ← mul_assoc, mul_comm _ ∞, mul_assoc]
    gcongr
  · exact eLorentzNorm'_add_measure_le f μ ν

theorem MemLorentz.add_measure [PseudoMetrizableSpace ε] {f : α → ε} (hμ : MemLorentz f p q μ)
    (hν : MemLorentz f p q ν) :
    MemLorentz f p q (μ + ν) :=
  (eLorentzNorm_add_measure_le f μ ν).trans_lt <| ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (LpAddConst_lt_top _) (LpAddConst_lt_top _))
    (ENNReal.add_lt_top.2 ⟨hμ, hν⟩)

theorem memLorentz_add_measure [PseudoMetrizableSpace ε] {f : α → ε} :
    MemLorentz f p q (μ + ν) ↔ MemLorentz f p q μ ∧ MemLorentz f p q ν where
  mp h := ⟨h.left_of_add_measure, h.right_of_add_measure⟩
  mpr h := h.1.add_measure h.2

end AddMeasure

section SMulMeasure

variable [TopologicalSpace ε] [ENorm ε]

omit [TopologicalSpace ε] in
lemma eLorentzNorm'_smul_measure (f : α → ε) (c : ℝ≥0∞) :
    eLorentzNorm' f p q (c • μ) = c ^ p.toReal⁻¹ * eLorentzNorm' f p q μ := by
  have hfun : (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * distribution f t (c • μ) ^ p.toReal⁻¹)
      = c ^ p.toReal⁻¹ • fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * distribution f t μ ^ p.toReal⁻¹ := by
    ext t
    simp only [distribution_smul_measure, Pi.smul_apply, smul_eq_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr ENNReal.toReal_nonneg)]
    ring
  simp only [eLorentzNorm', ENNReal.toReal_inv]
  rw [hfun, eLpNorm_const_smul''' (by fun_prop)]
  ring

theorem eLorentzNorm_smul_measure_of_ne_zero {c : ℝ≥0∞} (hc : c ≠ 0) (f : α → ε) (p q : ℝ≥0∞)
    (μ : Measure α) :
    eLorentzNorm f p q (c • μ) = c ^ p.toReal⁻¹ * eLorentzNorm f p q μ := by
  have hc' : c ^ p.toReal⁻¹ ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, hc, (inv_nonneg.mpr ENNReal.toReal_nonneg).not_gt]
  by_cases hf : AEStronglyMeasurable f μ; swap
  · have : ¬ AEStronglyMeasurable f (c • μ) := fun h ↦
      hf (h.mono_ac (Measure.absolutelyContinuous_smul hc))
    rw [eLorentzNorm_of_not_aestronglyMeasurable hf, eLorentzNorm_of_not_aestronglyMeasurable this,
      ENNReal.mul_top hc']
  have hfc : AEStronglyMeasurable f (c • μ) := hf.smul_measure c
  by_cases p_zero : p = 0
  · simp [p_zero, hf, hfc]
  by_cases p_top : p = ∞
  · simp [eLorentzNorm, hf, hfc, p_top, eLpNormEssSup_ennreal_smul_measure hc]
  rw [eLorentzNorm_eq_eLorentzNorm' p_zero p_top hf, eLorentzNorm_eq_eLorentzNorm' p_zero p_top hfc,
    eLorentzNorm'_smul_measure]

theorem MemLorentz.smul_measure {f : α → ε} {c : ℝ≥0∞} (hf : MemLorentz f p q μ) (hc : c ≠ ∞) :
    MemLorentz f p q (c • μ) := by
  obtain rfl | hc0 := eq_or_ne c 0
  · simp
  rw [memLorentz_iff, eLorentzNorm_smul_measure_of_ne_zero hc0]
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hc) hf

end SMulMeasure

section MapMeasure

variable [TopologicalSpace ε] [ContinuousENorm ε] {f : α → β} {g : β → ε}

theorem eLorentzNorm_map_measure (hg : AEStronglyMeasurable g (Measure.map f μ))
    (hf : AEMeasurable f μ) :
    eLorentzNorm g p q (Measure.map f μ) = eLorentzNorm (g ∘ f) p q μ :=
  eLorentzNorm_congr_distribution ⟨fun _ ↦ hg.comp_aemeasurable hf, fun _ ↦ hg⟩
    fun _ ↦ distribution_map hg hf

theorem memLorentz_map_measure_iff (hg : AEStronglyMeasurable g (Measure.map f μ))
    (hf : AEMeasurable f μ) :
    MemLorentz g p q (Measure.map f μ) ↔ MemLorentz (g ∘ f) p q μ := by
  rw [memLorentz_iff, memLorentz_iff, eLorentzNorm_map_measure hg hf]

theorem MemLorentz.comp_of_map (hg : MemLorentz g p q (Measure.map f μ)) (hf : AEMeasurable f μ) :
    MemLorentz (g ∘ f) p q μ :=
  (memLorentz_map_measure_iff hg.aestronglyMeasurable hf).1 hg

theorem eLorentzNorm_comp_measurePreserving {ν : Measure β} (hg : AEStronglyMeasurable g ν)
    (hf : MeasurePreserving f μ ν) :
    eLorentzNorm (g ∘ f) p q μ = eLorentzNorm g p q ν :=
  Eq.symm <| hf.map_eq ▸ eLorentzNorm_map_measure (hf.map_eq ▸ hg) hf.aemeasurable

theorem MemLorentz.comp_measurePreserving {ν : Measure β} (hg : MemLorentz g p q ν)
    (hf : MeasurePreserving f μ ν) :
    MemLorentz (g ∘ f) p q μ :=
  .comp_of_map (hf.map_eq.symm ▸ hg) hf.aemeasurable

end MapMeasure

section MeasurableEmbedding

variable [TopologicalSpace ε] [ENorm ε] {f : α → β} {g : β → ε}

theorem _root_.MeasurableEmbedding.eLorentzNorm_map_measure (hf : MeasurableEmbedding f) :
    eLorentzNorm g p q (Measure.map f μ) = eLorentzNorm (g ∘ f) p q μ :=
  eLorentzNorm_congr_distribution hf.aestronglyMeasurable_map_iff fun _ ↦ hf.distribution_map

theorem _root_.MeasurableEmbedding.memLorentz_map_measure_iff (hf : MeasurableEmbedding f) :
    MemLorentz g p q (Measure.map f μ) ↔ MemLorentz (g ∘ f) p q μ := by
  rw [memLorentz_iff, memLorentz_iff, hf.eLorentzNorm_map_measure]

theorem _root_.MeasurableEquiv.memLorentz_map_measure_iff (f : α ≃ᵐ β) :
    MemLorentz g p q (Measure.map f μ) ↔ MemLorentz (g ∘ f) p q μ :=
  f.measurableEmbedding.memLorentz_map_measure_iff

end MeasurableEmbedding

section Trim

variable [TopologicalSpace ε] [ContinuousENorm ε] {m : MeasurableSpace α}

theorem eLorentzNorm_trim (hm : m ≤ m0) {f : α → ε} (hf : StronglyMeasurable[m] f) :
    eLorentzNorm f p q (μ.trim hm) = eLorentzNorm f p q μ :=
  eLorentzNorm_congr_distribution
    ⟨fun _ ↦ (hf.mono hm).aestronglyMeasurable, fun _ ↦ hf.aestronglyMeasurable⟩
    fun _ ↦ distribution_trim hm hf

theorem eLorentzNorm_trim_ae (hm : m ≤ m0) {f : α → ε}
    (hf : AEStronglyMeasurable[m] f (μ.trim hm)) :
    eLorentzNorm f p q (μ.trim hm) = eLorentzNorm f p q μ := by
  rw [eLorentzNorm_congr_ae hf.ae_eq_mk, eLorentzNorm_congr_ae (ae_eq_of_ae_eq_trim hf.ae_eq_mk),
    eLorentzNorm_trim hm hf.stronglyMeasurable_mk]

theorem memLorentz_of_memLorentz_trim (hm : m ≤ m0) {f : α → ε}
    (hf : MemLorentz f p q (μ.trim hm)) :
    MemLorentz f p q μ :=
  (le_of_eq (eLorentzNorm_trim_ae hm hf.aestronglyMeasurable).symm).trans_lt hf

end Trim

end MeasureTheory
