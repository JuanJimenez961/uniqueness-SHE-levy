module

public import LevyIntegration.Characteristic
public import LevySHE.Admissible

@[expose] public section

open LevyIntegration LevyIntegration.Noise

/-!
# Drift and compensation for a general Lévy measure

The characteristic bounds the drift and the second moment after truncating
the transformed jump h z. When p < 1, Chong's drift convention identifies
the entire stopped drift with the compensator of the retained jumps.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace LevySHE

private theorem χ_indicator (h : ℝ) :
    (fun z => χ (h*z)) = {z : ℝ | ‖h*z‖ₑ ≤ 1}.indicator (fun z => h*z) := by
  ext z
  simp only [χ, indicator, mem_ofPred_eq, abs_iff_enorm]

namespace Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {p q : ℝ} {m : ℝ≥0∞} (ξ : Noise d P)


/-- The drift after stopping jumps whose transformed size exceeds m. -/
def stoppedDrift (h : ℝ) (m : ℝ≥0∞) : ℝ :=
  ξ.drift h + ∫ z in {z : ℝ | 1 < ‖h*z‖ₑ ∧ ‖h*z‖ₑ ≤ m}, h*z ∂ξ.ν

theorem scaled_band_le (h : ℝ) (m : ℝ≥0∞) :
    (∫⁻ z in {z : ℝ | 1 < ‖h*z‖ₑ ∧ ‖h*z‖ₑ ≤ m}, ‖h*z‖ₑ ∂ξ.ν) ≤
      m * scaledMoment ξ.ν 2 h := by
  have hf : Measurable (fun z : ℝ => (min 1 ‖h*z‖ₑ) ^ (2:ℝ)) := by fun_prop
  unfold scaledMoment
  rw [← lintegral_const_mul _ hf]
  refine le_trans ?_ (setLIntegral_le_lintegral {z : ℝ | 1 < ‖h*z‖ₑ ∧ ‖h*z‖ₑ ≤ m} _)
  apply setLIntegral_mono (measurable_const.mul hf)
  intro z hz
  change ‖h*z‖ₑ ≤ m * (min 1 ‖h*z‖ₑ) ^ (2:ℝ)
  rw [min_eq_left hz.1.le, ENNReal.one_rpow, mul_one]
  exact hz.2

theorem scaled_band_integrable (h : ℝ) (hfin : m ≠ ∞) :
    IntegrableOn (fun z => h*z) {z : ℝ | 1 < ‖h*z‖ₑ ∧ ‖h*z‖ₑ ≤ m} ξ.ν := by
  refine ⟨(measurable_const.mul measurable_id).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  exact lt_of_le_of_lt (ξ.scaled_band_le h m)
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hfin (ξ.scaled_two_finite h)))

theorem stoppedDrift_le (h : ℝ) (hm : 1 ≤ m) :
    ‖ξ.stoppedDrift h m‖ₑ ≤ m * ξ.characteristic h := by
  unfold stoppedDrift characteristic
  rw [mul_add]
  exact (eNorm_add_le _ _).trans (add_le_add (le_mul_of_one_le_left' hm)
    ((eNorm_integral_le_lintegral_eNorm fun z : ℝ => h*z).trans (ξ.scaled_band_le h m)))

theorem stopped_square_le (h : ℝ) (hm : 1 ≤ m) :
    scaledCutMoment ξ.ν 2 h m ≤ m ^ (2:ℝ) * ξ.characteristic h :=
  (scaledCutMoment_le ξ.ν (by norm_num : (0:ℝ) < 2) h hm).trans (mul_le_mul' le_rfl le_add_self)

theorem measurable_stoppedDrift (m : ℝ≥0∞) : Measurable (fun h => ξ.stoppedDrift h m) := by
  let _ := ξ.sigmaFinite
  let A := {u : ℝ × ℝ | 1 < ‖u.1*u.2‖ₑ ∧ ‖u.1*u.2‖ₑ ≤ m}
  have ha : MeasurableSet A :=
    (measurableSet_lt measurable_const (measurable_fst.mul measurable_snd).eNorm).inter
      (measurableSet_le (measurable_fst.mul measurable_snd).eNorm measurable_const)
  have hi : Measurable (Function.uncurry
      (fun h z : ℝ => {z : ℝ | 1 < ‖h*z‖ₑ ∧ ‖h*z‖ₑ ≤ m}.indicator (fun z => h*z) z)) := by
    have hu : Function.uncurry
        (fun h z : ℝ => {z : ℝ | 1 < ‖h*z‖ₑ ∧ ‖h*z‖ₑ ≤ m}.indicator (fun z => h*z) z) =
        A.indicator (fun u => u.1*u.2) := by
      ext u
      simp only [A, Function.uncurry, indicator, mem_ofPred_eq]
    rw [hu]
    exact (measurable_fst.mul measurable_snd).indicator ha
  have hb (h : ℝ) : MeasurableSet {z : ℝ | 1 < ‖h*z‖ₑ ∧ ‖h*z‖ₑ ≤ m} :=
    (measurableSet_lt measurable_const (measurable_const.mul measurable_id).eNorm).inter
      (measurableSet_le (measurable_const.mul measurable_id).eNorm measurable_const)
  simpa only [stoppedDrift, integral_indicator (hb _), Pi.add_def] using ξ.measurable_drift.add
    (hi.stronglyMeasurable.integral_prod_right (ν := ξ.ν)).measurable

/-- The intensity of jumps above the unit threshold is bounded by the characteristic. -/
theorem transformed_tail_le (h : ℝ) (hm : 1 ≤ m) :
    ξ.ν {z : ℝ | m < ‖h*z‖ₑ} ≤ ξ.characteristic h := by
  refine le_trans ?_ (show scaledMoment ξ.ν 2 h ≤ ξ.characteristic h from le_add_self)
  rw [← setLIntegral_one]
  unfold scaledMoment
  refine le_trans ?_ (setLIntegral_le_lintegral {z : ℝ | m < ‖h*z‖ₑ} _)
  apply setLIntegral_mono (by fun_prop)
  intro z hz
  simp only [min_eq_left (hm.trans (le_of_lt hz)), ENNReal.one_rpow, le_refl]

private theorem χ_eq_indicator :
    χ = {z : ℝ | ‖z‖ₑ ≤ 1}.indicator (fun z => z) := by
  simpa only [one_mul] using χ_indicator 1

private theorem measurable_small : MeasurableSet {z : ℝ | ‖z‖ₑ ≤ 1} :=
  measurableSet_le measurable_id.eNorm measurable_const

private theorem measurable_transformed (h : ℝ) :
    MeasurableSet {z : ℝ | ‖h*z‖ₑ ≤ 1} :=
  measurableSet_le (measurable_const.mul measurable_id).eNorm measurable_const

variable (hc : Chong d ξ.ν ξ.b p q)

include hc

private theorem integrable_χ (hp : p ≤ 1) : Integrable χ ξ.ν := by
  rw [χ_eq_indicator, integrable_indicator_iff measurable_small]
  rcases hp.eq_or_lt with heq | hlt
  · subst p
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    simpa only [smallMoment, ENNReal.rpow_one] using lt_top_iff_ne_top.mpr hc.hs
  · exact hc.small_drift_integrable hlt

theorem small_transformed_integrable (hp : p ≤ 1) (h : ℝ) :
    IntegrableOn (fun z => h*z) {z : ℝ | ‖h*z‖ₑ ≤ 1} ξ.ν := by
  have hj := (ξ.drift_integrable h).add ((ξ.integrable_χ hc hp).const_mul h)
  rw [← integrable_indicator_iff (measurable_transformed h), ← χ_indicator]
  simpa only [Pi.add_def, sub_add_cancel] using hj

theorem drift_eq_compensator_of_centered (hp : p ≤ 1)
    (hcenter : ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν) (h : ℝ) :
    ξ.drift h = ∫ z in {z : ℝ | ‖h*z‖ₑ ≤ 1}, h*z ∂ξ.ν := by
  have hi := ξ.integrable_χ hc hp
  have hs := measurable_transformed h
  have hj : Integrable (fun z => χ (h*z)) ξ.ν := by
    rw [χ_indicator, integrable_indicator_iff hs]
    exact ξ.small_transformed_integrable hc hp h
  have hb : ξ.b = ∫ z, χ z ∂ξ.ν := by
    rw [hcenter, χ_eq_indicator, integral_indicator measurable_small]
  unfold drift
  rw [integral_sub hj (hi.const_mul h), integral_const_mul, hb]
  rw [show (∫ z, χ (h*z) ∂ξ.ν) = ∫ z in {z : ℝ | ‖h*z‖ₑ ≤ 1}, h*z ∂ξ.ν by
    rw [χ_indicator, integral_indicator hs]]
  ring

theorem drift_eq_compensator (hp : p < 1) (h : ℝ) :
    ξ.drift h = ∫ z in {z : ℝ | ‖h*z‖ₑ ≤ 1}, h*z ∂ξ.ν :=
  ξ.drift_eq_compensator_of_centered hc hp.le (hc.hb hp) h

/-- The compensator is absolutely convergent for each finite cutoff. -/
theorem stopped_transformed_integrable (hp : p ≤ 1) (h : ℝ) (hfin : m ≠ ∞) :
    IntegrableOn (fun z => h*z) {z : ℝ | ‖h*z‖ₑ ≤ m} ξ.ν := by
  refine ((ξ.small_transformed_integrable hc hp h).union
    (ξ.scaled_band_integrable h hfin)).mono_set ?_
  intro z hz
  rcases le_or_gt ‖h*z‖ₑ 1 with h0 | h0
  · exact Or.inl h0
  · exact Or.inr ⟨h0, hz⟩

/-- For p < 1 the drift cancels the entire compensator, at every finite m ≥ 1. -/
theorem stoppedDrift_eq_compensator (hp : p < 1) (h : ℝ) (hm : 1 ≤ m) (hfin : m ≠ ∞) :
    ξ.stoppedDrift h m = ∫ z in {z : ℝ | ‖h*z‖ₑ ≤ m}, h*z ∂ξ.ν := by
  have hd : Disjoint {z : ℝ | ‖h*z‖ₑ ≤ 1} {z : ℝ | 1 < ‖h*z‖ₑ ∧ ‖h*z‖ₑ ≤ m} :=
    disjoint_left.mpr fun _ hz hx => (not_lt_of_ge hz) hx.1
  have hs : MeasurableSet {z : ℝ | 1 < ‖h*z‖ₑ ∧ ‖h*z‖ₑ ≤ m} :=
    (measurableSet_lt measurable_const (measurable_const.mul measurable_id).eNorm).inter
      (measurableSet_le (measurable_const.mul measurable_id).eNorm measurable_const)
  have hu : {z : ℝ | ‖h*z‖ₑ ≤ 1} ∪ {z : ℝ | 1 < ‖h*z‖ₑ ∧ ‖h*z‖ₑ ≤ m} =
      {z : ℝ | ‖h*z‖ₑ ≤ m} := by
    ext z
    exact ⟨fun hz => hz.elim (fun h0 => le_trans h0 hm) And.right, fun hz =>
      (le_or_gt ‖h*z‖ₑ 1).imp_right (fun h0 => ⟨h0, hz⟩)⟩
  rw [stoppedDrift, ξ.drift_eq_compensator hc hp, ← setIntegral_union hd hs
    (ξ.small_transformed_integrable hc hp.le h) (ξ.scaled_band_integrable h hfin), hu]

omit hc in
private theorem integral_enorm_of_nonneg {μ : Measure ℝ} {f : ℝ → ℝ}
    (hi : Integrable f μ) (hn : ∀ᵐ z ∂μ, 0 ≤ f z) :
    ‖∫ z, f z ∂μ‖ₑ = ∫⁻ z, ‖f z‖ₑ ∂μ := by
  have hn' : 0 ≤ᵐ[μ] f := hn
  rw [Real.eNorm_of_nonneg (integral_nonneg_of_ae hn'),
    ofReal_integral_eq_lintegral_ofReal hi hn']
  exact lintegral_congr_ae (hn.mono fun _ hz => (Real.eNorm_of_nonneg hz).symm)

omit hc in
private theorem integral_enorm_of_one_sign {μ : Measure ℝ} {f : ℝ → ℝ}
    (hi : Integrable f μ) (hn : (∀ᵐ z ∂μ, 0 ≤ f z) ∨ (∀ᵐ z ∂μ, f z ≤ 0)) :
    ‖∫ z, f z ∂μ‖ₑ = ∫⁻ z, ‖f z‖ₑ ∂μ := by
  rcases hn with hn | hn
  · exact integral_enorm_of_nonneg hi hn
  · have ht := integral_enorm_of_nonneg hi.neg (hn.mono fun _ hz => neg_nonneg.mpr hz)
    simpa only [Pi.neg_apply, integral_neg, eNorm_neg] using ht

/-- The one-sided alternative allows p = 1 if the drift is centered explicitly. -/
theorem drift_enorm_one_sign (hp : p ≤ 1)
    (hcenter : ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    (hsign : (∀ᵐ z ∂ξ.ν, 0 ≤ z) ∨ (∀ᵐ z ∂ξ.ν, z ≤ 0)) (h : ℝ) :
    ‖ξ.drift h‖ₑ = ∫⁻ z in {z : ℝ | ‖h*z‖ₑ ≤ 1}, ‖h*z‖ₑ ∂ξ.ν := by
  rw [ξ.drift_eq_compensator_of_centered hc hp hcenter]
  apply integral_enorm_of_one_sign (ξ.small_transformed_integrable hc hp h)
  rcases le_total 0 h with hh | hh <;> rcases hsign with hz | hz
  · exact Or.inl (ae_restrict_of_ae (hz.mono fun _ h0 => mul_nonneg hh h0))
  · exact Or.inr (ae_restrict_of_ae (hz.mono fun _ h0 => mul_nonpos_of_nonneg_of_nonpos hh h0))
  · exact Or.inr (ae_restrict_of_ae (hz.mono fun _ h0 => mul_nonpos_of_nonpos_of_nonneg hh h0))
  · exact Or.inl (ae_restrict_of_ae (hz.mono fun _ h0 => mul_nonneg_of_nonpos_of_nonpos hh h0))

/-- In the one-sided case the first truncated moment is controlled without (M). -/
theorem scaled_one_le_characteristic (hp : p ≤ 1)
    (hcenter : ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    (hsign : (∀ᵐ z ∂ξ.ν, 0 ≤ z) ∨ (∀ᵐ z ∂ξ.ν, z ≤ 0)) (h : ℝ) :
    scaledMoment ξ.ν 1 h ≤ ξ.characteristic h := by
  unfold characteristic scaledMoment
  rw [ξ.drift_enorm_one_sign hc hp hcenter hsign h,
    ← lintegral_add_compl (fun z : ℝ => (min 1 ‖h*z‖ₑ) ^ (1:ℝ)) (measurable_transformed h)]
  apply add_le_add
  · apply lintegral_mono
    intro z
    simp only [ENNReal.rpow_one, min_le_right]
  · refine le_trans ?_ (setLIntegral_le_lintegral {z : ℝ | ‖h*z‖ₑ ≤ 1}ᶜ _)
    apply setLIntegral_mono (by fun_prop)
    intro z hz
    have ht : 1 ≤ ‖h*z‖ₑ := le_of_not_ge hz
    simp only [min_eq_left ht, ENNReal.one_rpow, le_refl]

theorem stopped_one_le_characteristic (hp : p ≤ 1)
    (hcenter : ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    (hsign : (∀ᵐ z ∂ξ.ν, 0 ≤ z) ∨ (∀ᵐ z ∂ξ.ν, z ≤ 0)) (h : ℝ) (hm : 1 ≤ m) :
    scaledCutMoment ξ.ν 1 h m ≤ m * ξ.characteristic h := by
  have he := scaledCutMoment_le ξ.ν (by norm_num : (0:ℝ) < 1) h hm
  rw [ENNReal.rpow_one] at he
  exact he.trans (mul_le_mul' le_rfl (ξ.scaled_one_le_characteristic hc hp hcenter hsign h))

end Noise
end LevySHE
