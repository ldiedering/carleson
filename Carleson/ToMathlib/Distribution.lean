module

public import Carleson.ToMathlib.ENorm
public import Carleson.ToMathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# The distribution function

The distribution function of a function `f : α → ε` with respect to a measure `μ` is
`t ↦ μ {x | t < ‖f x‖ₑ}`, for thresholds `t : ℝ≥0∞`. It underlies the layer cake representation,
weak `L^p` spaces, Lorentz spaces and real interpolation.

## Main definitions

* `MeasureTheory.distribution f t μ`: the distribution function `μ {x | t < ‖f x‖ₑ}`.

## References

* G. B. Folland, *Real Analysis. Modern Techniques and Their Applications*, Section 6.3.
* L. Grafakos, *Classical Fourier Analysis*, Section 1.1.
-/

-- Upstreaming status: all of this should go into mathlib, eventually.
-- Most lemmas have the right form, but proofs can often be golfed.
-- Some enorm lemmas require some mathlib refactoring first, so they can be unified with their
-- analogue in current mathlib. Such refactorings include (1) adding a Weak(Pseudo)EMetricSpace
-- class, (2) generalising all lemmas about enorms and • to this setting.

@[expose] public section

noncomputable section

open NNReal ENNReal MeasureTheory Set Filter Topology Function

namespace MeasureTheory

variable {α β ε ε' ε₁ ε₂ : Type*} {m : MeasurableSpace α} {mβ : MeasurableSpace β} {μ ν : Measure α}
  {p t s : ℝ≥0∞}

section ENorm

variable [ENorm ε] [ENorm ε'] [ENorm ε₁] [ENorm ε₂] {f g : α → ε} {g₁ : α → ε₁} {g₂ : α → ε₂}

/-- The superlevel sets `{x | t < ‖f x‖ₑ}` decrease as `t` increases. -/
lemma antitone_setOf_lt_enorm : Antitone fun t : ℝ≥0∞ ↦ {x | t < ‖f x‖ₑ} :=
  fun _ _ h _ hx ↦ h.trans_lt hx

/-! ### The distribution function `d_f` -/

/-- The distribution function `t ↦ μ {x | t < ‖f x‖ₑ}` of a function `f`. -/
def distribution (f : α → ε) (t : ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  μ {x | t < ‖f x‖ₑ}

@[simp]
lemma distribution_top (f : α → ε) (μ : Measure α) : distribution f ∞ μ = 0 := by
  simp [distribution]

@[gcongr]
lemma distribution_mono_right (h : t ≤ s) : distribution f s μ ≤ distribution f t μ :=
  measure_mono fun _ a ↦ lt_of_le_of_lt h a

lemma antitone_distribution : Antitone (fun t ↦ distribution f t μ) :=
  fun _ _ h ↦ distribution_mono_right h

lemma distribution_congr_ae (h : f =ᵐ[μ] g) :
    distribution f t μ = distribution g t μ := by
  apply measure_congr
  filter_upwards [h] with y hy
  rw [hy]

@[fun_prop]
lemma measurable_distribution : Measurable (fun t ↦ distribution f t μ) :=
  antitone_distribution.measurable

@[fun_prop]
lemma _root_.Measurable.distribution {g : β → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun y : β ↦ distribution f (g y) μ) := by
  fun_prop

/-- If (almost) every point where `‖f‖ₑ` exceeds `t` is a point where `‖g₁‖ₑ` exceeds `t₁` or
`‖g₂‖ₑ` exceeds `t₂`, then the distribution function of `f` at `t` is bounded by the sum of those of
`g₁` at `t₁` and `g₂` at `t₂`. -/
lemma distribution_le_add_of_ae {t₁ t₂ : ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, t < ‖f x‖ₑ → t₁ < ‖g₁ x‖ₑ ∨ t₂ < ‖g₂ x‖ₑ) :
    distribution f t μ ≤ distribution g₁ t₁ μ + distribution g₂ t₂ μ := by
  refine (measure_mono_ae' (measure_mono_null ?_ (ae_iff.mp h))).trans
    (measure_union_le {x | t₁ < ‖g₁ x‖ₑ} {x | t₂ < ‖g₂ x‖ₑ})
  exact fun _ hx h' ↦ hx.2 (h' hx.1)

lemma distribution_add_le_of_enorm {A : ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ A * (‖g₁ x‖ₑ + ‖g₂ x‖ₑ)) :
    distribution f (A * (t + s)) μ ≤ distribution g₁ t μ + distribution g₂ s μ := by
  refine distribution_le_add_of_ae (h.mono fun x hx hfx ↦ ?_)
  by_contra! h'
  obtain ⟨h₁, h₂⟩ := h'
  exact hfx.not_ge (hx.trans (by gcongr))

lemma distribution_mul_le_of_enorm {A : ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ A * ‖g₁ x‖ₑ * ‖g₂ x‖ₑ) :
    distribution f (A * t * s) μ ≤ distribution g₁ t μ + distribution g₂ s μ := by
  refine distribution_le_add_of_ae (h.mono fun x hx hfx ↦ ?_)
  by_contra! h'
  obtain ⟨h₁, h₂⟩ := h'
  exact hfx.not_ge (hx.trans (by gcongr))

lemma approx_above_superset (t₀ : ℝ≥0∞) :
    ⋃ n, (fun n : ℕ ↦ {x | t₀ + (↑n)⁻¹ < ‖f x‖ₑ}) n = {x | t₀ < ‖f x‖ₑ} := by
  ext y
  constructor <;> intro h
  · obtain ⟨n, wn⟩ := exists_exists_eq_and.mp h
    calc
      t₀ ≤ t₀ + (↑n)⁻¹ := le_self_add
      _  < ‖f y‖ₑ      := wn
  · have h₁ : Iio (‖f y‖ₑ - t₀) ∈ 𝓝 0 := Iio_mem_nhds (tsub_pos_of_lt h)
    have h₂ := ENNReal.tendsto_inv_nat_nhds_zero h₁
    simp only [mem_map, mem_atTop_sets, mem_preimage, mem_Iio] at h₂
    rcases h₂ with ⟨n, wn⟩
    simpa using ⟨n, lt_tsub_iff_left.mp (wn n (Nat.le_refl n))⟩

lemma tendsto_measure_iUnion_distribution (t₀ : ℝ≥0∞) :
    Filter.Tendsto (⇑μ ∘ (fun n : ℕ ↦ {x | t₀ + (↑n)⁻¹ < ‖f x‖ₑ}))
      Filter.atTop (nhds (μ ({x | t₀ < ‖f x‖ₑ}))) := by
  rw [← approx_above_superset]
  refine tendsto_measure_iUnion_atTop fun a b h x h₁ ↦ ?_
  calc
    _ ≤ t₀ + (↑a)⁻¹ := by gcongr
    _ < _ := h₁

-- TODO: better lemma name!
lemma select_neighborhood_distribution (t₀ : ℝ≥0∞) (l : ℝ≥0∞)
    (hu : l < distribution f t₀ μ) :
    ∃ n : ℕ, l < distribution f (t₀ + (↑n)⁻¹) μ := by
  have h := (tendsto_measure_iUnion_distribution t₀) (Ioi_mem_nhds hu)
  simp only [mem_map, mem_atTop_sets, mem_preimage, comp_apply, mem_Ioi] at h
  rcases h with ⟨n, wn⟩
  exact ⟨n, wn n (Nat.le_refl n)⟩

lemma continuousWithinAt_distribution (t₀ : ℝ≥0∞) :
    ContinuousWithinAt (distribution f · μ) (Ioi t₀) t₀ := by
  rcases (eq_top_or_lt_top t₀) with rfl | t₀nottop
  · exact continuousWithinAt_of_notMem_closure (by simp)
  · rcases (eq_top_or_lt_top (distribution f t₀ μ)) with db_top | db_not_top
    -- Case: distribution f t₀ μ = ⊤
    · simp only [ContinuousWithinAt, db_top, ENNReal.tendsto_nhds_top_iff_nnreal]
      intro b
      have h₀ : ∃ n : ℕ, ↑b < distribution f (t₀ + (↑n)⁻¹) μ :=
        select_neighborhood_distribution _ _ (db_top ▸ coe_lt_top)
      rcases h₀ with ⟨n, wn⟩
      refine mem_inf_iff_superset.mpr ⟨Iio (t₀ + (↑n)⁻¹), ?_, ?_⟩
      · exact Iio_mem_nhds (lt_add_right t₀nottop.ne_top (ENNReal.inv_ne_zero.mpr (by finiteness)))
      · exact ⟨Ioi t₀, by simp, fun z h₁ ↦ wn.trans_le (distribution_mono_right (le_of_lt h₁.1))⟩
    -- Case: distribution f t₀ μ < ⊤
    · refine (ENNReal.tendsto_nhds db_not_top.ne_top).mpr fun ε ε_gt_0 ↦ ?_
      refine mem_inf_iff_superset.mpr ?_
      rcases eq_zero_or_pos (distribution f t₀ μ) with db_zero | db_not_zero
      -- Case: distribution f t₀ μ = 0
      · use Ico 0 (t₀ + 1)
        constructor
        · refine IsOpen.mem_nhds isOpen_Ico_zero ?_
          simp [lt_add_right t₀nottop.ne_top one_ne_zero]
        · use Ioi t₀
          refine ⟨by simp, fun z hz ↦ ?_⟩
          rw [db_zero]
          simp only [zero_le, tsub_eq_zero_of_le, zero_add]
          have h₂ : distribution f z μ ≤ distribution f t₀ μ :=
            distribution_mono_right (le_of_lt hz.2)
          rw [db_zero] at h₂
          change distribution f z μ ∈ Icc 0 ε
          rw [nonpos_iff_eq_zero.mp h₂]
          exact ⟨zero_le, zero_le⟩
      -- Case: 0 < distribution f t₀ μ
      · obtain ⟨n, wn⟩ :=
          select_neighborhood_distribution t₀ _
            (ENNReal.sub_lt_self db_not_top.ne_top db_not_zero.ne' ε_gt_0.ne')
        use Iio (t₀ + (↑n)⁻¹)
        constructor
        · exact Iio_mem_nhds
            (lt_add_right t₀nottop.ne_top (ENNReal.inv_ne_zero.mpr (by finiteness)))
        · refine ⟨Ioi t₀, by simp, fun z h ↦ ⟨?_, ?_⟩⟩
          · calc
              distribution f t₀ μ - ε
                ≤ distribution f (t₀ + (↑n)⁻¹) μ := le_of_lt wn
              _ ≤ distribution f z μ             := distribution_mono_right (le_of_lt h.1)
          · calc
              distribution f z μ
                ≤ distribution f t₀ μ := distribution_mono_right (le_of_lt h.2)
              _ ≤ distribution f t₀ μ + ε := le_self_add

-- TODO: investigate generalising this to enorm classes
-- This requires adding enorm versions of NormOneClass and NormMulClass
lemma distribution_pow {R : Type*} [SeminormedRing R] [NormOneClass R] [NormMulClass R]
    (f : α → R) (t : ℝ≥0∞) (μ : Measure α) {n : ℕ} (hn : n ≠ 0) :
    distribution (f ^ n) (t ^ n) μ = distribution f t μ := by
  simp_rw [distribution, Pi.pow_apply]
  refine congrArg μ <| ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [mem_ofPred_eq, enorm_pow (f x) n] at hx; simpa using lt_of_pow_lt_pow_left' n hx
  · rw [mem_ofPred_eq, enorm_pow (f x) n]; exact ENNReal.pow_right_strictMono hn hx

@[gcongr only]
lemma distribution_mono_enorm_ae {g : α → ε'} (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    distribution f t μ ≤ distribution g t μ := by
  have h₀ : {x | t < ‖f x‖ₑ} \ {x | t < ‖g x‖ₑ} ⊆ {x | ¬‖f x‖ₑ ≤ ‖g x‖ₑ} := fun x ↦ by
    simp_rw [Set.mem_sdiff, mem_ofPred_eq, not_lt, not_le, and_imp]
    intro i₁ i₂; simpa using i₂.trans_lt i₁
  calc
    _ ≤ μ ({x | t < ‖f x‖ₑ} ∩ {x | t < ‖g x‖ₑ})
      + μ ({x | t < ‖f x‖ₑ} \ {x | t < ‖g x‖ₑ}) := measure_le_inter_add_sdiff μ _ _
    _ = μ ({x | t < ‖f x‖ₑ} ∩ {x | t < ‖g x‖ₑ}) := by rw [measure_mono_null h₀ h, add_zero]
    _ ≤ _ := by apply measure_mono; simp

lemma distribution_mono_enorm {g : α → ε'} (h : ∀ x, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    distribution f t μ ≤ distribution g t μ :=
  distribution_mono_enorm_ae (ae_of_all _ h)

@[gcongr only]
lemma distribution_mono {g : α → ε'} (h₁ : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) (h₂ : t ≤ s) :
    distribution f s μ ≤ distribution g t μ :=
  (distribution_mono_enorm_ae h₁).trans (distribution_mono_right h₂)

lemma distribution_eq_zero_iff : distribution f t μ = 0 ↔ eLpNormEssSup f μ ≤ t := by
  rw [distribution, eLpNormEssSup]
  rw [← compl_compl {x | t < ‖f x‖ₑ}, ← mem_ae_iff, compl_def]
  simp only [mem_ofPred_eq, not_lt]
  constructor
  · intro h
    apply essSup_le_of_ae_le _
    filter_upwards [h] using by simp
  · rw [essSup]
    intro h
    filter_upwards [ENNReal.eventually_le_limsup ..] with x hx using hx.trans h

lemma distribution_eLpNormEssSup : distribution f (eLpNormEssSup f μ) μ = 0 :=
  meas_essSup_lt

-- TODO: make this an iff?
lemma distribution_zero_of_ae_enorm_zero (h : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0) :
    distribution f t μ = 0 := by
  rw [distribution, ← nonpos_iff_eq_zero]
  calc _
    _ ≤ μ {x | 0 < ‖f x‖ₑ} := by
      apply measure_mono
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      exact pos_of_gt hx
    _ = μ {x | ‖f x‖ₑ ≠ 0} := by
      congr
      ext x
      apply bot_lt_iff_ne_bot
    _ = 0 := by
      exact ae_iff.mp h

lemma support_distribution :
    (fun t ↦ distribution f t μ).support = Iio (eLpNormEssSup f μ) := by
  ext t
  simp [distribution_eq_zero_iff]

lemma distribution_const {a : ε} :
    distribution (fun _ : α ↦ a) t μ = (Iio ‖a‖ₑ).indicator (fun _ ↦ μ univ) t := by
  by_cases ht : t < ‖a‖ₑ <;> simp [distribution, ht]

lemma distribution_comp_fst {ν : Measure β} [SFinite ν] :
    distribution (fun x : α × β ↦ f x.1) t (μ.prod ν) = distribution f t μ * ν univ := by
  have : {x : α × β | t < ‖f x.1‖ₑ} = {x | t < ‖f x‖ₑ} ×ˢ Set.univ := by
    ext ⟨x, y⟩
    rw [Set.mem_prod]
    simp
  rw [distribution, distribution, this, Measure.prod_prod]

/-- If `‖g‖ₑ = c * ‖f‖ₑ`, then the distribution function of `g` at `t` is that of `f` at `t / c`. -/
lemma distribution_eq_of_enorm_eq_mul {g : α → ε'} {c : ℝ≥0∞} (h : c ≠ 0 ∨ t ≠ 0)
    (h' : c ≠ ∞ ∨ t ≠ ∞) (hfg : ∀ x, ‖g x‖ₑ = c * ‖f x‖ₑ) :
    distribution g t μ = distribution f (t / c) μ := by
  simp only [distribution, hfg]
  congr with x
  rw [mul_comm]
  exact (ENNReal.div_lt_iff h h').symm

/-! ### Operations on the measure -/

lemma eLpNormEssSup_eq_sInf_distribution (f : α → ε) (μ : Measure α) :
    eLpNormEssSup f μ = sInf {t | distribution f t μ = 0} :=
  essSup_eq_sInf μ _

lemma distribution_mono_measure (h : ν ≤ μ) : distribution f t ν ≤ distribution f t μ :=
  h _

@[simp]
lemma distribution_smul_measure (c : ℝ≥0∞) :
    distribution f t (c • μ) = c * distribution f t μ := by
  simp [distribution]

lemma distribution_enorm_rpow (f : α → ε) {r : ℝ} (hr : 0 < r) :
    distribution (‖f ·‖ₑ ^ r) t μ = distribution f (t ^ r⁻¹) μ := by
  simp only [distribution, enorm_eq_self]
  congr with x
  exact (ENNReal.rpow_inv_lt_iff hr).symm

@[simp]
lemma distribution_add_measure :
    distribution f t (μ + ν) = distribution f t μ + distribution f t ν := by
  simp [distribution]

lemma _root_.MeasurableEmbedding.distribution_map {g : β → ε} {f : α → β}
    (hf : MeasurableEmbedding f) :
    distribution g t (Measure.map f μ) = distribution (g ∘ f) t μ :=
  hf.map_apply _ _

end ENorm

section ContinuousENorm

variable [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}

@[measurability]
lemma nullMeasurableSet_lt_enorm (hf : AEStronglyMeasurable f μ) :
    NullMeasurableSet {x | t < ‖f x‖ₑ} μ :=
  nullMeasurableSet_lt aemeasurable_const hf.enorm

@[measurability]
lemma measurableSet_lt_enorm [MeasurableSpace ε] [OpensMeasurableSpace ε]
    (hf : Measurable f) : MeasurableSet {x | t < ‖f x‖ₑ} :=
  measurableSet_lt measurable_const hf.enorm

lemma distribution_map {g : β → ε} {f : α → β} (hg : AEStronglyMeasurable g (Measure.map f μ))
    (hf : AEMeasurable f μ) :
    distribution g t (Measure.map f μ) = distribution (g ∘ f) t μ :=
  Measure.map_apply₀ hf (hg.enorm.nullMeasurable measurableSet_Ioi)

lemma distribution_trim {m₁ m₂ : MeasurableSpace α} (hm : m₁ ≤ m₂) {ν : Measure[m₂] α}
    (hf : StronglyMeasurable[m₁] f) :
    distribution f t (ν.trim hm) = distribution f t ν :=
  trim_measurableSet_eq hm ((@StronglyMeasurable.enorm _ m₁ _ _ _ _ hf) measurableSet_Ioi)

/-! ### Chebyshev–Markov inequalities -/

lemma distribution_le_mul_pow_eLpNorm_enorm (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ⊤)
    (ht : t ≠ 0) (hmeas_top : t = ⊤ → μ {x | ‖f x‖ₑ = ⊤} = 0) :
    distribution f t μ ≤ t⁻¹ ^ p.toReal * eLpNorm f p μ ^ p.toReal := by
  apply (meas_ge_le_mul_pow_eLpNorm_enorm μ hp_ne_zero hp_ne_top ht hmeas_top).trans'
  rw [distribution]
  gcongr with x
  grind

/-- A function in `L^p` for `0 < p < ∞` has finite distribution function at every `t > 0`,
by the Chebyshev–Markov inequality. -/
lemma MemLp.distribution_lt_top (hf : MemLp f p μ) (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ∞)
    (ht : t ≠ 0) : distribution f t μ < ∞ := by
  by_cases ht_top : t = ∞
  · simp [ht_top]
  exact (measure_mono fun _ ↦ le_of_lt (α := ℝ≥0∞)).trans_lt
    (hf.meas_ge_lt_top'_enorm hp_ne_zero hp_ne_top ht (by simp [ht_top]))

/-- **Markov's inequality** for the distribution function. -/
lemma mul_distribution_le_lintegral [MeasurableSpace ε] [OpensMeasurableSpace ε]
    (hf : AEMeasurable f μ) (t : ℝ≥0∞) : t * distribution f t μ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ :=
  (mul_le_mul_right (measure_mono fun _ ↦ le_of_lt (α := ℝ≥0∞)) t).trans
    (mul_meas_ge_le_lintegral₀ hf.enorm t)

lemma distribution_le_lintegral_div [MeasurableSpace ε] [OpensMeasurableSpace ε]
    (hf : AEMeasurable f μ) (ht : t ≠ 0) : distribution f t μ ≤ (∫⁻ x, ‖f x‖ₑ ∂μ) / t := by
  by_cases ht_top : t = ∞
  · simp [ht_top]
  rw [ENNReal.le_div_iff_mul_le (.inl ht) (.inl ht_top), mul_comm]
  exact mul_distribution_le_lintegral hf t

end ContinuousENorm

section ESeminormedAddMonoid

variable [TopologicalSpace ε] [ESeminormedAddMonoid ε] {f g : α → ε}

lemma distribution_add_le :
    distribution (f + g) (t + s) μ ≤ distribution f t μ + distribution g s μ := by
  refine distribution_le_add_of_ae (ae_of_all _ fun x hx ↦ ?_)
  by_contra! h'
  obtain ⟨h₁, h₂⟩ := h'
  exact hx.not_ge ((enorm_add_le _ _).trans (add_le_add h₁ h₂))

lemma distribution_eq_zero_of_ae_zero (h : f =ᵐ[μ] 0) : distribution f t μ = 0 := by
  apply distribution_zero_of_ae_enorm_zero
  filter_upwards [h] with x hx using (by simp [hx])

@[simp] lemma distribution_zero : distribution (0 : α → ε) t μ = 0 :=
  distribution_eq_zero_of_ae_zero ae_eq_rfl

lemma distribution_indicator_eq {s : Set α} :
    distribution (s.indicator f) t μ = μ (s ∩ {x | t < ‖f x‖ₑ}) := by
  rw [distribution]
  congr 1 with x
  by_cases hx : x ∈ s <;> simp [hx]

-- Lemma 1.1.24 of [Ian Tice]
lemma distribution_indicator_le_measure {s : Set α} :
    distribution (s.indicator f) t μ ≤ μ s := by
  rw [distribution_indicator_eq]
  exact measure_mono inter_subset_left

lemma distribution_indicator_const {s : Set α} {a : ε} :
    distribution (s.indicator fun _ ↦ a) t μ = (Iio ‖a‖ₑ).indicator (fun _ ↦ μ s) t := by
  rw [distribution_indicator_eq]
  by_cases ht : t < ‖a‖ₑ <;> simp [ht]

lemma distribution_indicator_setOf_lt_enorm :
    distribution ({x | t < ‖f x‖ₑ}.indicator f) s μ
      = min (distribution f t μ) (distribution f s μ) := by
  rw [distribution_indicator_eq]
  by_cases h : t ≤ s
  · rw [inter_eq_right.mpr (antitone_setOf_lt_enorm h), min_eq_right (distribution_mono_right h)]
    rfl
  · push Not at h
    rw [inter_eq_left.mpr (antitone_setOf_lt_enorm h.le),
      min_eq_left (distribution_mono_right h.le)]
    rfl

lemma distribution_indicator_compl_setOf_lt_enorm (hf : AEStronglyMeasurable f μ)
    (ht : distribution f t μ ≠ ∞) :
    distribution ({x | t < ‖f x‖ₑ}ᶜ.indicator f) s μ
      = distribution f s μ - distribution f t μ := by
  rw [distribution_indicator_eq]
  by_cases h : t ≤ s
  · rw [tsub_eq_zero_of_le (distribution_mono_right h), ← measure_empty (μ := μ)]
    rw [← sdiff_eq_compl_inter, sdiff_eq_empty.mpr (antitone_setOf_lt_enorm h)]
  · push Not at h
    rw [← sdiff_eq_compl_inter,
      measure_sdiff (antitone_setOf_lt_enorm h.le) (nullMeasurableSet_lt_enorm hf) ht]
    rfl

lemma distribution_add_of_disjoint_support (h : Disjoint (Function.support f) (Function.support g))
    (hg : AEStronglyMeasurable g μ) :
    distribution (f + g) t μ = distribution f t μ + distribution g t μ := by
  simp only [distribution]
  rw [← measure_union₀]
  · congr 1
    ext x
    simp only [Pi.add_apply, mem_ofPred_eq, mem_union]
    by_cases hxf : x ∈ support f
    · have := disjoint_left.mp h hxf
      simp_all
    · simp_all
  · apply nullMeasurableSet_lt aemeasurable_const hg.enorm
  · apply Disjoint.aedisjoint
    apply disjoint_of_subset _ _ h
    · intro x
      simp only [mem_ofPred_eq, mem_support, ne_eq]
      intro h'
      have := LT.lt.ne_bot h'
      rw [ENNReal.bot_eq_zero] at this
      contrapose this
      rw [this, enorm_zero]
    · intro x
      simp only [mem_ofPred_eq, mem_support, ne_eq]
      intro h'
      have := LT.lt.ne_bot h'
      rw [ENNReal.bot_eq_zero] at this
      contrapose this
      rw [this, enorm_zero]

end ESeminormedAddMonoid

section ENormedAddMonoid

variable [TopologicalSpace ε] [ENormedAddMonoid ε] {f : α → ε}

lemma setOf_enorm_pos_eq_support : {x | 0 < ‖f x‖ₑ} = f.support := by
  ext x
  simp [pos_iff_ne_zero]

lemma distribution_zero_eq_measure_support : distribution f 0 μ = μ f.support := by
  rw [distribution, setOf_enorm_pos_eq_support]

end ENormedAddMonoid

section SMul

variable {𝕜 : Type*} [ENorm ε] [ENorm 𝕜] [SMul 𝕜 ε] [ENormSMulClass 𝕜 ε] {f : α → ε}

/-- Scaling a function by `c` rescales the argument of its distribution function by `‖c‖ₑ`. -/
lemma distribution_const_smul {c : 𝕜} (h : ‖c‖ₑ ≠ 0 ∨ t ≠ 0) (h' : ‖c‖ₑ ≠ ∞ ∨ t ≠ ∞) :
    distribution (c • f) t μ = distribution f (t / ‖c‖ₑ) μ :=
  distribution_eq_of_enorm_eq_mul h h' fun x ↦ enorm_smul c (f x)

end SMul

section ENNReal

variable {f : α → ℝ≥0∞}

lemma distribution_div_const {a : ℝ≥0∞} (h : a ≠ ⊤ ∨ t ≠ 0) (h' : a ≠ 0 ∨ t ≠ ⊤) :
    distribution (fun x ↦ f x / a) t μ = distribution f (a * t) μ := by
  rw [distribution_eq_of_enorm_eq_mul (f := f) (c := a⁻¹) (by simpa) (by simpa)
    fun x ↦ by simp [ENNReal.div_eq_inv_mul], ENNReal.div_eq_inv_mul, inv_inv]

end ENNReal

section NormedGroup

variable {𝕜 E₁ E₂ E₃ : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]

lemma _root_.ContinuousLinearMap.distribution_le {f : α → E₁} {g : α → E₂}
    (L : E₁ →L[𝕜] E₂ →L[𝕜] E₃) :
    distribution (fun x ↦ L (f x) (g x)) (‖L‖ₑ * t * s) μ ≤
    distribution f t μ + distribution g s μ :=
  distribution_mul_le_of_enorm (ae_of_all _ fun x ↦ L.le_opENorm₂ (f x) (g x))

end NormedGroup

end MeasureTheory
