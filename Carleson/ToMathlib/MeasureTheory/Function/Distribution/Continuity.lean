module

public import Carleson.ToMathlib.MeasureTheory.Function.Distribution.Defs
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Topology.Order.Monotone

/-!
# Continuity of the distribution function

The distribution function `t ↦ distribution f t μ` is right-continuous
(`continuousWithinAt_distribution`): as `t` decreases to `t₀`, the superlevel sets
`{x | t < ‖f x‖ₑ}` increase to `{x | t₀ < ‖f x‖ₑ}`.

As `t → ∞`, the distribution function tends to the measure of `{x | ‖f x‖ₑ = ∞}`, provided it is
finite at some finite threshold (`tendsto_distribution_natCast_atTop`,
`tendsto_distribution_nnreal_atTop`, `tendsto_distribution_nhdsLT_top`). Since
`distribution f ∞ μ = 0`, it is left-continuous at `∞` if and only if `‖f‖ₑ < ∞` almost everywhere
(`continuousWithinAt_distribution_top_iff`).
-/

@[expose] public section

noncomputable section

open NNReal ENNReal Set Filter Topology

namespace MeasureTheory

variable {α ε : Type*} {m : MeasurableSpace α} {μ : Measure α}

section ENorm

variable [ENorm ε] {f : α → ε}

lemma iUnion_setOf_add_inv_lt_enorm (t : ℝ≥0∞) :
    ⋃ n : ℕ, {x | t + (n : ℝ≥0∞)⁻¹ < ‖f x‖ₑ} = {x | t < ‖f x‖ₑ} := by
  ext y
  constructor <;> intro h
  · obtain ⟨n, wn⟩ := mem_iUnion.mp h
    exact (le_self_add : t ≤ t + (n : ℝ≥0∞)⁻¹).trans_lt wn
  · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt h).ne'
    exact mem_iUnion.mpr ⟨n, lt_tsub_iff_left.mp hn⟩

lemma distribution_eq_iSup_add_inv (t : ℝ≥0∞) :
    distribution f t μ = ⨆ n : ℕ, distribution f (t + (n : ℝ≥0∞)⁻¹) μ := by
  rw [distribution, ← iUnion_setOf_add_inv_lt_enorm t]
  exact (Antitone.comp antitone_setOf_lt_enorm fun _ _ h ↦ by gcongr).measure_iUnion

lemma tendsto_distribution_add_inv (t : ℝ≥0∞) :
    Tendsto (fun n : ℕ ↦ distribution f (t + (n : ℝ≥0∞)⁻¹) μ) atTop
      (𝓝 (distribution f t μ)) := by
  rw [distribution_eq_iSup_add_inv t]
  exact tendsto_atTop_iSup fun _ _ h ↦ distribution_mono_right (by gcongr)

lemma distribution_eq_iSup_gt (t : ℝ≥0∞) : distribution f t μ = ⨆ s > t, distribution f s μ := by
  refine le_antisymm ?_ (iSup₂_le fun s hs ↦ distribution_mono_right hs.le)
  rcases eq_or_ne t ∞ with rfl | ht
  · simp
  rw [distribution_eq_iSup_add_inv t]
  exact iSup_le fun n ↦ le_iSup₂_of_le (t + (n : ℝ≥0∞)⁻¹) (ENNReal.lt_add_right ht (by simp)) le_rfl

/-- The distribution function is right-continuous. -/
lemma continuousWithinAt_distribution (t : ℝ≥0∞) :
    ContinuousWithinAt (distribution f · μ) (Ioi t) t := by
  rw [ContinuousWithinAt]
  convert antitone_distribution.tendsto_nhdsGT t using 2
  rw [sSup_image]
  exact distribution_eq_iSup_gt t

lemma iInter_setOf_natCast_lt_enorm :
    ⋂ n : ℕ, {x | (n : ℝ≥0∞) < ‖f x‖ₑ} = {x | ‖f x‖ₑ = ∞} := by
  ext x
  simp only [mem_iInter, mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun h n ↦ by simp [h]⟩
  by_contra hx
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx
  exact (h n).not_gt hn

lemma exists_natCast_distribution_ne_top {t : ℝ≥0∞} (ht : t ≠ ∞) (h : distribution f t μ ≠ ∞) :
    ∃ n : ℕ, distribution f n μ ≠ ∞ := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt ht
  exact ⟨n, ne_top_of_le_ne_top h (distribution_mono_right hn.le)⟩

end ENorm

section ContinuousENorm

variable [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}

/-- If the distribution function of `f` is finite at some natural number, then it tends to the
measure of `{x | ‖f x‖ₑ = ∞}` along the natural numbers. -/
lemma tendsto_distribution_natCast_atTop (hf : AEStronglyMeasurable f μ)
    (h : ∃ n : ℕ, distribution f n μ ≠ ∞) :
    Tendsto (fun n : ℕ ↦ distribution f n μ) atTop (𝓝 (μ {x | ‖f x‖ₑ = ∞})) := by
  rw [← iInter_setOf_natCast_lt_enorm]
  exact tendsto_measure_iInter_atTop (fun _ ↦ nullMeasurableSet_lt_enorm hf)
    (fun _ _ h ↦ antitone_setOf_lt_enorm (by exact_mod_cast h)) h

lemma iInf_distribution_natCast (hf : AEStronglyMeasurable f μ)
    (h : ∃ n : ℕ, distribution f n μ ≠ ∞) :
    ⨅ n : ℕ, distribution f n μ = μ {x | ‖f x‖ₑ = ∞} :=
  tendsto_nhds_unique (tendsto_atTop_iInf fun _ _ hmn ↦ distribution_mono_right (by gcongr))
    (tendsto_distribution_natCast_atTop hf h)

/-- If the distribution function of `f` is finite at some `t < ∞`, then it tends to the measure of
`{x | ‖f x‖ₑ = ∞}` as `t` tends to `∞` from below. -/
lemma tendsto_distribution_nhdsLT_top (hf : AEStronglyMeasurable f μ)
    (h : ∃ t ≠ ∞, distribution f t μ ≠ ∞) :
    Tendsto (distribution f · μ) (𝓝[<] ∞) (𝓝 (μ {x | ‖f x‖ₑ = ∞})) := by
  obtain ⟨t, ht, h⟩ := h
  convert antitone_distribution.tendsto_nhdsLT ∞ using 2
  rw [sInf_image, ← iInf_distribution_natCast hf (exists_natCast_distribution_ne_top ht h)]
  refine le_antisymm (le_iInf₂ fun s hs ↦ ?_)
    (le_iInf fun n ↦ iInf₂_le (n : ℝ≥0∞) (mem_Iio.mpr (natCast_lt_top n)))
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hs.ne
  exact iInf_le_of_le n (distribution_mono_right hn.le)

/-- If the distribution function of `f` is finite at some `t : ℝ≥0`, then it tends to the measure
of `{x | ‖f x‖ₑ = ∞}` as `t → ∞`. -/
lemma tendsto_distribution_nnreal_atTop (hf : AEStronglyMeasurable f μ)
    (h : ∃ t : ℝ≥0, distribution f t μ ≠ ∞) :
    Tendsto (fun t : ℝ≥0 ↦ distribution f t μ) atTop (𝓝 (μ {x | ‖f x‖ₑ = ∞})) := by
  obtain ⟨t, h⟩ := h
  exact (tendsto_distribution_nhdsLT_top hf ⟨t, coe_ne_top, h⟩).comp
    (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_coe_nhds_top.mpr tendsto_id, .of_forall fun _ ↦ coe_lt_top⟩)

/-- Since `distribution f ∞ μ = 0`, the distribution function is left-continuous at `∞` if and only
if `‖f‖ₑ < ∞` almost everywhere (provided it is finite at some `t < ∞`). -/
lemma continuousWithinAt_distribution_top_iff (hf : AEStronglyMeasurable f μ)
    (h : ∃ t ≠ ∞, distribution f t μ ≠ ∞) :
    ContinuousWithinAt (distribution f · μ) (Iio ∞) ∞ ↔ ∀ᵐ x ∂μ, ‖f x‖ₑ ≠ ∞ := by
  have : (𝓝[<] (∞ : ℝ≥0∞)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_top⟩
  rw [ContinuousWithinAt, distribution_top, ae_iff]
  simp only [ne_eq, not_not]
  exact ⟨fun h' ↦ tendsto_nhds_unique (tendsto_distribution_nhdsLT_top hf h) h',
    fun h' ↦ h' ▸ tendsto_distribution_nhdsLT_top hf h⟩

end ContinuousENorm

end MeasureTheory
