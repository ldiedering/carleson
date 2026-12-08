module

public import Carleson.ToMathlib.MeasureTheory.Function.LorentzSeminorm.Basic

/-!
# Monotonicity of the Lorentz seminorm in the second exponent

For `0 < p < ∞` and `0 < r₁ ≤ r₂ ≤ ∞`, we prove
`‖f‖_{L^{p,r₂}} ≤ (r₁ / p) ^ (1 / r₁ - 1 / r₂) * ‖f‖_{L^{p,r₁}}`,
see `eLorentzNorm_le_eLorentzNorm_of_exponent_le_right`. In particular `L^{p,r₁} ⊆ L^{p,r₂}`
(`MemLorentz.mono_exponent_right`), `L^{p,q} ⊆ L^p` for `q ≤ p` (`MemLorentz.memLp`) and
`‖f‖_{L^{p,∞}} ≤ ‖f‖_{L^p}` (`eLorentzNorm_exponent_top_right_le_eLpNorm`).

## Proof sketch

Write `φ(t) = d_f(t) ^ (1 / p)` (an antitone function), `g(t) = t * φ(t)` and `ν = dt / t`, so that
`‖f‖_{L^{p,r}} = p ^ (1 / r) * ‖g‖_{L^r(ν)}` and `‖f‖_{L^{p,∞}} = ⨆ t, g t`.
1. Since `φ` is antitone, `∫ g ^ r dν ≥ ∫_{t < s} t ^ (r - 1) φ(s) ^ r dt = g(s) ^ r / r`, hence
   `⨆ t, g t ≤ r ^ (1 / r) * ‖g‖_{L^r(ν)}`.
2. `∫ g ^ r₂ dν ≤ (⨆ t, g t) ^ (r₂ - r₁) * ∫ g ^ r₁ dν`.

## References

* L. Grafakos, *Classical Fourier analysis*, Proposition 1.4.10
-/

-- Upstreaming status: proofs should be cleaned up and probably morelemmas should be extracted;
-- depends on upstreaming `LorentzSeminorm.Basic` first

public section

noncomputable section

open TopologicalSpace MeasureTheory Filter

open scoped NNReal ENNReal Topology

variable {α ε : Type*} {m0 : MeasurableSpace α} {p q : ℝ≥0∞} {μ : Measure α} [ENorm ε]

namespace MeasureTheory

section Auxiliary

/-- For an antitone function `φ` and `0 < r < ∞`, the value `s * φ s` is bounded by the
`L^r(dt / t)`-norm of `t ↦ t * φ t`, up to the constant `r ^ (1 / r)`. -/
lemma mul_le_rpow_mul_eLpNorm_withDensity_inv {φ : ℝ≥0 → ℝ≥0∞} (hφ : Antitone φ) {r : ℝ≥0∞}
    (r_ne_zero : r ≠ 0) (r_ne_top : r ≠ ∞) (s : ℝ≥0) :
    s * φ s ≤ r ^ r.toReal⁻¹ *
      eLpNorm (fun t : ℝ≥0 ↦ t * φ t) r (volume.withDensity fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹) := by
  set R := r.toReal
  have hR : 0 < R := ENNReal.toReal_pos r_ne_zero r_ne_top
  have hφm : Measurable φ := hφ.measurable
  have hIio : ENNReal.ofNNReal ⁻¹' Set.Iio (s : ℝ≥0∞) = Set.Iio s := by ext; simp
  have key : ((s : ℝ≥0∞) * φ s) ^ R
      ≤ r * ∫⁻ t : ℝ≥0, (t : ℝ≥0∞)⁻¹ * ((t : ℝ≥0∞) * φ t) ^ R := by
    calc ((s : ℝ≥0∞) * φ s) ^ R
      _ = r * (φ s ^ R * ((s : ℝ≥0∞) ^ R / r)) := by
        rw [mul_left_comm, ENNReal.mul_div_cancel r_ne_zero r_ne_top,
          ENNReal.mul_rpow_of_nonneg _ _ hR.le, mul_comm]
      _ = r * (φ s ^ R * ∫⁻ t in Set.Iio s, (t : ℝ≥0∞) ^ (R - 1)) := by
        rw [← hIio, ← setLIntegral_ennreal_eq_setLintegral_of_nnreal
            (f := fun t ↦ t ^ (R - 1)) measurableSet_Iio,
          setLIntegral_Iio_rpow (by linarith), sub_add_cancel, ENNReal.ofReal_toReal r_ne_top]
      _ = r * ∫⁻ t in Set.Iio s, (t : ℝ≥0∞)⁻¹ * ((t : ℝ≥0∞) * φ s) ^ R := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        congr 1
        refine setLIntegral_congr_fun_ae measurableSet_Iio ?_
        filter_upwards [Measure.ae_ne volume 0] with t ht _
        have ht' : (t : ℝ≥0∞) ≠ 0 := by simpa using ht
        rw [ENNReal.mul_rpow_of_nonneg _ _ hR.le, ENNReal.rpow_sub _ _ ht' ENNReal.coe_ne_top,
          ENNReal.rpow_one, ENNReal.div_eq_inv_mul]
        ring
      _ ≤ r * ∫⁻ t in Set.Iio s, (t : ℝ≥0∞)⁻¹ * ((t : ℝ≥0∞) * φ t) ^ R := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_Iio fun t ht ↦ ?_) r
        gcongr
        exact hφ (le_of_lt ht)
      _ ≤ r * ∫⁻ t : ℝ≥0, (t : ℝ≥0∞)⁻¹ * ((t : ℝ≥0∞) * φ t) ^ R :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) r
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal r_ne_zero r_ne_top (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop)]
  simp only [enorm_eq_self, Pi.mul_apply, one_div]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  calc (s : ℝ≥0∞) * φ s
    _ = (((s : ℝ≥0∞) * φ s) ^ R) ^ R⁻¹ := (ENNReal.rpow_rpow_inv hR.ne' _).symm
    _ ≤ _ := ENNReal.rpow_le_rpow key (by positivity)

lemma lintegral_rpow_le_iSup_rpow_mul_lintegral_rpow {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {h : β → ℝ≥0∞} (hh : Measurable h) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ x, h x ^ b ∂ν ≤ (⨆ x, h x) ^ (b - a) * ∫⁻ x, h x ^ a ∂ν := by
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun x ↦ ?_
  calc h x ^ b
    _ = h x ^ (b - a) * h x ^ a := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hab) ha, sub_add_cancel]
    _ ≤ (⨆ x, h x) ^ (b - a) * h x ^ a :=
      mul_le_mul_left (ENNReal.rpow_le_rpow (le_iSup h x) (sub_nonneg.mpr hab)) _

lemma toReal_inv_sub_toReal_inv_nonneg {r₁ r₂ : ℝ≥0∞} (r₁_ne_zero : r₁ ≠ 0) (hr : r₁ ≤ r₂) :
    0 ≤ r₁.toReal⁻¹ - r₂.toReal⁻¹ := by
  rcases eq_or_ne r₂ ∞ with rfl | r₂_ne_top
  · simp
  exact sub_nonneg.mpr <| inv_anti₀
    (ENNReal.toReal_pos r₁_ne_zero (ne_top_of_le_ne_top r₂_ne_top hr))
    (ENNReal.toReal_mono r₂_ne_top hr)

end Auxiliary

theorem eLorentzNorm'_le_eLorentzNorm'_of_exponent_le_right {f : α → ε} {r₁ r₂ : ℝ≥0∞}
    (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞) (r₁_ne_zero : r₁ ≠ 0) (r₁_ne_top : r₁ ≠ ∞)
    (hr : r₁ ≤ r₂) :
    eLorentzNorm' f p r₂ μ ≤ (r₁ / p) ^ (r₁.toReal⁻¹ - r₂.toReal⁻¹) * eLorentzNorm' f p r₁ μ := by
  set φ : ℝ≥0 → ℝ≥0∞ := fun t ↦ distribution f t μ ^ p.toReal⁻¹ with φ_def
  have hφ : Antitone φ := fun a b hab ↦
    ENNReal.rpow_le_rpow (distribution_mono_right (by exact_mod_cast hab)) (by positivity)
  have hφm : Measurable φ := hφ.measurable
  set g : ℝ≥0 → ℝ≥0∞ := fun t ↦ t * φ t with g_def
  have hg : Measurable g := by fun_prop
  set ν := volume.withDensity fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ with ν_def
  have hL (r : ℝ≥0∞) : eLorentzNorm' f p r μ = p ^ r.toReal⁻¹ * eLpNorm g r ν := by
    simp only [eLorentzNorm', ENNReal.toReal_inv, g_def, φ_def, ν_def]
  set R₁ := r₁.toReal
  have hR₁ : 0 < R₁ := ENNReal.toReal_pos r₁_ne_zero r₁_ne_top
  set E := eLpNorm g r₁ ν with E_def
  set c := R₁⁻¹ - r₂.toReal⁻¹
  have hc : 0 ≤ c := toReal_inv_sub_toReal_inv_nonneg r₁_ne_zero hr
  have hS : ⨆ t, g t ≤ r₁ ^ R₁⁻¹ * E :=
    iSup_le (mul_le_rpow_mul_eLpNorm_withDensity_inv hφ r₁_ne_zero r₁_ne_top)
  -- the constant: `(r₁ / p) ^ c * p ^ (1 / r₁) = r₁ ^ c * p ^ (1 / r₂)`
  have hconst : (r₁ / p) ^ c * (p ^ R₁⁻¹ * E) = p ^ r₂.toReal⁻¹ * (r₁ ^ c * E) := by
    have hpc : p ^ R₁⁻¹ = p ^ c * p ^ r₂.toReal⁻¹ := by
      rw [← ENNReal.rpow_add _ _ p_ne_zero p_ne_top, sub_add_cancel]
    have hpc0 : p ^ c ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr p_ne_zero) p_ne_top).ne'
    have hpctop : p ^ c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hc p_ne_top
    rw [ENNReal.div_rpow_of_nonneg _ _ hc, hpc, ← mul_assoc, ← mul_assoc (r₁ ^ c / p ^ c),
      ENNReal.div_mul_cancel hpc0 hpctop]
    ring
  rw [hL, hL, hconst]
  rcases eq_or_ne r₂ ∞ with rfl | r₂_ne_top
  · have : c = R₁⁻¹ := by simp [c]
    simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul, this]
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable, ν_def,
      eLpNormEssSup_withDensity (by fun_prop) (by simp)]
    refine le_trans ?_ hS
    simp only [eLpNormEssSup, enorm_eq_self]
    exact essSup_le_of_ae_le _ (Eventually.of_forall fun t ↦ le_iSup g t)
  set R₂ := r₂.toReal
  have hR₁₂ : R₁ ≤ R₂ := ENNReal.toReal_mono r₂_ne_top hr
  have hR₂ : 0 < R₂ := hR₁.trans_le hR₁₂
  have r₂_ne_zero : r₂ ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr r₁_ne_zero) hr).ne'
  have hEpow : E ^ R₁ = ∫⁻ t, g t ^ R₁ ∂ν := by
    rw [E_def, eLpNorm_eq_lintegral_rpow_enorm_toReal r₁_ne_zero r₁_ne_top hg.aestronglyMeasurable]
    simp only [enorm_eq_self, one_div]
    exact ENNReal.rpow_inv_rpow hR₁.ne' _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal r₂_ne_zero r₂_ne_top hg.aestronglyMeasurable]
  simp only [enorm_eq_self, one_div]
  refine mul_le_mul_right ?_ _
  calc (∫⁻ t, g t ^ R₂ ∂ν) ^ R₂⁻¹
    _ ≤ ((⨆ t, g t) ^ (R₂ - R₁) * E ^ R₁) ^ R₂⁻¹ := by
      rw [hEpow]
      gcongr
      exact lintegral_rpow_le_iSup_rpow_mul_lintegral_rpow hg hR₁.le hR₁₂
    _ ≤ ((r₁ ^ R₁⁻¹ * E) ^ (R₂ - R₁) * E ^ R₁) ^ R₂⁻¹ := by
      gcongr ((?_ ^ (R₂ - R₁) * _) ^ _)
    _ = r₁ ^ c * E := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hR₁₂), ← ENNReal.rpow_mul, mul_assoc,
        ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hR₁₂) hR₁.le, sub_add_cancel,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        ENNReal.rpow_rpow_inv hR₂.ne']
      congr 2
      change R₁⁻¹ * (R₂ - R₁) * R₂⁻¹ = R₁⁻¹ - R₂⁻¹
      field_simp

/-- **Monotonicity of the Lorentz seminorm in the second exponent**: for `p ≠ ∞` and
`0 < r₁ ≤ r₂`, `‖f‖_{L^{p,r₂}} ≤ (r₁ / p) ^ (1 / r₁ - 1 / r₂) * ‖f‖_{L^{p,r₁}}`. -/
theorem eLorentzNorm_le_eLorentzNorm_of_exponent_le_right [TopologicalSpace ε] {f : α → ε}
    {r₁ r₂ : ℝ≥0∞} (p_ne_top : p ≠ ∞) (r₁_ne_zero : r₁ ≠ 0) (hr : r₁ ≤ r₂) :
    eLorentzNorm f p r₂ μ
      ≤ (r₁ / p) ^ (r₁.toReal⁻¹ - r₂.toReal⁻¹) * eLorentzNorm f p r₁ μ := by
  have hc := toReal_inv_sub_toReal_inv_nonneg r₁_ne_zero hr
  have hC : (r₁ / p) ^ (r₁.toReal⁻¹ - r₂.toReal⁻¹) ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, ENNReal.div_eq_zero_iff, r₁_ne_zero, p_ne_top, hc.not_gt]
  by_cases hf : AEStronglyMeasurable f μ; swap
  · simp [eLorentzNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top hC]
  by_cases p_zero : p = 0
  · simp [p_zero, hf]
  rcases eq_or_ne r₁ ∞ with rfl | r₁_ne_top
  · simp [top_le_iff.mp hr]
  rw [eLorentzNorm_eq_eLorentzNorm' p_zero p_ne_top hf,
    eLorentzNorm_eq_eLorentzNorm' p_zero p_ne_top hf]
  exact eLorentzNorm'_le_eLorentzNorm'_of_exponent_le_right p_zero p_ne_top r₁_ne_zero r₁_ne_top hr

lemma MemLorentz.mono_exponent_right [TopologicalSpace ε] {r₁ r₂ : ℝ≥0∞} (r₁_pos : 0 < r₁)
    (r₁_le_r₂ : r₁ ≤ r₂) {f : α → ε} (hf : MemLorentz f p r₁ μ) :
    MemLorentz f p r₂ μ := by
  have meas := hf.aestronglyMeasurable
  rcases eq_or_ne r₁ ∞ with rfl | r₁_ne_top
  · rwa [top_le_iff.mp r₁_le_r₂]
  by_cases p_top : p = ∞
  · -- for `r₁ < ∞`, `L^{∞,r₁}` only contains functions which vanish almost everywhere
    have hess : eLpNormEssSup f μ = 0 := by
      rw [memLorentz_iff] at hf
      simp only [eLorentzNorm, meas, p_top, r₁_pos.ne', r₁_ne_top, ↓reduceIte,
        ENNReal.top_ne_zero] at hf
      by_contra h
      exact hf.ne (ENNReal.top_mul h)
    rw [memLorentz_iff]
    simp [eLorentzNorm, meas, p_top, hess]
  by_cases p_zero : p = 0
  · simp [p_zero, meas]
  refine (eLorentzNorm_le_eLorentzNorm_of_exponent_le_right p_top r₁_pos.ne' r₁_le_r₂).trans_lt
    (ENNReal.mul_lt_top ?_ hf)
  exact ENNReal.rpow_lt_top_of_nonneg (toReal_inv_sub_toReal_inv_nonneg r₁_pos.ne' r₁_le_r₂)
    (ENNReal.div_ne_top r₁_ne_top p_zero)

/-- A function in `L^{p,q}` with `p ≠ 0` and `q ≠ 0` is almost everywhere finite. -/
theorem MemLorentz.ae_ne_top [TopologicalSpace ε] {f : α → ε} (hf : MemLorentz f p q μ)
    (p_ne_zero : p ≠ 0) (q_ne_zero : q ≠ 0) :
    ∀ᵐ x ∂μ, ‖f x‖ₑ ≠ ∞ := by
  have hm := hf.aestronglyMeasurable
  replace hf : eLorentzNorm f p ∞ μ < ∞ :=
    hf.mono_exponent_right (pos_iff_ne_zero.mpr q_ne_zero) le_top
  by_cases p_top : p = ∞
  · rw [p_top, eLorentzNorm_exponent_top_top hm] at hf
    simp_rw [← lt_top_iff_ne_top]
    exact ae_lt_of_essSup_lt hf
  rw [ae_iff]
  simp only [ne_eq, not_not]
  set A := {x | ‖f x‖ₑ = ∞}
  set C := eLorentzNorm f p ∞ μ
  have hp : 0 < p.toReal⁻¹ := inv_pos.mpr (ENNReal.toReal_pos p_ne_zero p_top)
  -- `μ A ^ (1 / p) ≤ C / (n + 1)` for all `n`
  have hle (n : ℕ) : μ A ^ p.toReal⁻¹ ≤ C * ((n : ℝ≥0∞) + 1)⁻¹ := by
    rw [← ENNReal.div_eq_inv_mul.trans (mul_comm _ _),
      ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
    have := mul_distribution_rpow_le_eLorentzNorm_exponent_top_right hm p_ne_zero p_top (n + 1)
    push_cast at this
    refine le_trans ?_ this
    gcongr
    exact measure_mono fun x (hx : ‖f x‖ₑ = ∞) ↦ by
      simp only [Set.mem_ofPred_eq, hx]
      exact ENNReal.coe_lt_top
  have hlim : Filter.Tendsto (fun n : ℕ ↦ C * ((n : ℝ≥0∞) + 1)⁻¹) Filter.atTop (nhds 0) := by
    rw [← mul_zero C]
    refine ENNReal.Tendsto.const_mul ?_ (.inr hf.ne)
    have := (Filter.tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
    simpa using this
  have h0 : μ A ^ p.toReal⁻¹ = 0 := le_antisymm (ge_of_tendsto' hlim hle) zero_le
  simpa [ENNReal.rpow_eq_zero_iff, hp, hp.not_gt] using h0

section ContinuousENorm

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]

/-- The weak `L^p` seminorm is bounded by the `L^p` seminorm. -/
theorem eLorentzNorm_exponent_top_right_le_eLpNorm {f : α → ε} (hf : AEStronglyMeasurable f μ) :
    eLorentzNorm f p ∞ μ ≤ eLpNorm f p μ := by
  by_cases p_zero : p = 0
  · simp [p_zero, hf]
  by_cases p_top : p = ∞
  · simp [p_top, hf]
  refine (eLorentzNorm_le_eLorentzNorm_of_exponent_le_right p_top p_zero le_top).trans_eq ?_
  simp [ENNReal.div_self p_zero p_top, eLorentzNorm_eq_eLpNorm hf]

lemma MemLorentz.memLp {f : α → ε} (hf : MemLorentz f p q μ) (h : q ∈ Set.Ioc 0 p) :
    MemLp f p μ := by
  rw [← memLorentz_iff_memLp]
  exact hf.mono_exponent_right h.1 h.2

end ContinuousENorm

end MeasureTheory
