module

public import LevySHE.Core
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open LevyIntegration

/-!
# Truncation estimates for a general jump measure

All estimates use an arbitrary measure on real marks. The two moment
conditions enter separately, so neither a density nor symmetry is required.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace LevySHE

noncomputable def smallMoment (ν : Measure ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in {z : ℝ | ‖z‖ₑ ≤ 1}, ‖z‖ₑ ^ p ∂ν

noncomputable def largeMoment (ν : Measure ℝ) (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in {z : ℝ | 1 < ‖z‖ₑ}, ‖z‖ₑ ^ q ∂ν

noncomputable def cutMoment (ν : Measure ℝ) (p : ℝ) (H : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z in {z : ℝ | ‖z‖ₑ ≤ H}, ‖z‖ₑ ^ p ∂ν

noncomputable def bandMoment (ν : Measure ℝ) (r : ℝ) (H : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z in {z : ℝ | 1 < ‖z‖ₑ ∧ ‖z‖ₑ ≤ H}, ‖z‖ₑ ^ r ∂ν

noncomputable def cutDrift (ν : Measure ℝ) (b : ℝ) (H : ℝ≥0∞) : ℝ :=
  b + ∫ z in {z : ℝ | 1 < ‖z‖ₑ ∧ ‖z‖ₑ ≤ H}, z ∂ν

variable {ν : Measure ℝ} {p q r : ℝ} {H : ℝ≥0∞}

/-- The two moments in Chong's condition control M_p(1). -/
theorem jumpMoment_one_le (ν : Measure ℝ) (hp : 0 < p) (hq : 0 < q) :
    jumpMoment ν p 1 ≤ smallMoment ν p + largeMoment ν q := by
  have hm : MeasurableSet {z : ℝ | ‖z‖ₑ ≤ 1} :=
    measurableSet_le measurable_id.eNorm measurable_const
  have he : {z : ℝ | ‖z‖ₑ ≤ 1}ᶜ = {z : ℝ | 1 < ‖z‖ₑ} := by
    ext
    simp
  unfold jumpMoment smallMoment largeMoment
  rw [← lintegral_add_compl _ hm, he]
  apply add_le_add
  · exact lintegral_mono fun z => ENNReal.rpow_le_rpow (min_le_right _ _) hp.le
  · apply setLIntegral_mono (measurable_id.eNorm.pow_const q)
    intro z hz
    change 1 < ‖z‖ₑ at hz
    rw [min_eq_left hz.le, ENNReal.one_rpow]
    exact ENNReal.one_le_rpow hz.le hq

theorem jumpMoment_one_ne_top (hp : 0 < p) (hq : 0 < q)
    (hs : smallMoment ν p ≠ ∞) (hl : largeMoment ν q ≠ ∞) :
    jumpMoment ν p 1 ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hs, hl⟩) (jumpMoment_one_le ν hp hq)

/-- The tail intensity is at most the large mark moment divided by H^q. -/
theorem tail_le (ν : Measure ℝ) (hq : 0 < q) (hH : 1 ≤ H) (hfin : H ≠ ∞) :
    ν {z : ℝ | H < ‖z‖ₑ} ≤ largeMoment ν q / H ^ q := by
  have hn := (ENNReal.rpow_pos_of_nonneg (zero_lt_one.trans_le hH) hq.le).ne'
  apply (ENNReal.le_div_iff_mul_le (.inl hn) (.inl (ENNReal.rpow_ne_top_of_nonneg hq.le hfin))).mpr
  rw [mul_comm, ← setLIntegral_const]
  refine le_trans ?_ (lintegral_mono_set
    (s := {z : ℝ | H < ‖z‖ₑ}) (fun _ hz => lt_of_le_of_lt hH hz))
  exact setLIntegral_mono (measurable_id.eNorm.pow_const q)
    (fun _ hz => ENNReal.rpow_le_rpow (le_of_lt hz) hq.le)

/-- For any exponent r, the contribution from 1 < |z| ≤ H grows at
most as H raised to the positive part of r − q. -/
theorem bandMoment_le (ν : Measure ℝ) (r : ℝ) (hq : 0 < q) (H : ℝ≥0∞) :
    bandMoment ν r H ≤ H ^ (max (r - q) 0) * largeMoment ν q := by
  let A := {z : ℝ | 1 < ‖z‖ₑ ∧ ‖z‖ₑ ≤ H}
  have ha : A ⊆ {z : ℝ | 1 < ‖z‖ₑ} := fun _ hz => hz.1
  have he : 0 ≤ max (r - q) 0 := le_max_right _ _
  unfold largeMoment
  have hmeas : Measurable (fun z : ℝ => ‖z‖ₑ ^ q) := measurable_id.eNorm.pow_const q
  rw [← lintegral_const_mul _ hmeas]
  refine le_trans ?_ (lintegral_mono_set ha)
  apply setLIntegral_mono (measurable_const.mul (measurable_id.eNorm.pow_const q))
  intro z hz
  have hr : r ≤ max (r - q) 0 + q := sub_le_iff_le_add.mp (le_max_left _ _)
  refine (ENNReal.rpow_le_rpow_of_exponent_le hz.1.le hr).trans ?_
  rw [ENNReal.rpow_add_of_nonneg _ _ he hq.le]
  exact mul_le_mul' (ENNReal.rpow_le_rpow hz.2 he) le_rfl

/-- The jump part of (2.12), before substituting H = h_M(y). -/
theorem cutMoment_le (ν : Measure ℝ) (hq : 0 < q) (hqp : q ≤ p) (hH : 1 ≤ H) :
    cutMoment ν p H ≤ smallMoment ν p + H ^ (p - q) * largeMoment ν q := by
  have hs : {z : ℝ | ‖z‖ₑ ≤ H} =
      {z : ℝ | ‖z‖ₑ ≤ 1} ∪ {z : ℝ | 1 < ‖z‖ₑ ∧ ‖z‖ₑ ≤ H} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun hz => or_iff_not_imp_left.mpr fun h => ⟨lt_of_not_ge h, hz⟩,
      fun h => h.elim (fun hz => hz.trans hH) And.right⟩
  unfold cutMoment
  rw [hs]
  have h := bandMoment_le ν p hq H
  rw [max_eq_left (sub_nonneg.mpr hqp)] at h
  exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl h)

theorem cutMoment_ne_top (hq : 0 < q) (hqp : q ≤ p) (hH : 1 ≤ H) (hfin : H ≠ ∞)
    (hs : smallMoment ν p ≠ ∞) (hl : largeMoment ν q ≠ ∞) :
    cutMoment ν p H ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨hs, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hqp) hfin) hl⟩)
    (cutMoment_le ν hq hqp hH)

/-- The compensating integral in the drift is absolutely convergent. -/
theorem band_integrable (hq : 0 < q) (hfin : H ≠ ∞) (hl : largeMoment ν q ≠ ∞) :
    Integrable (fun z : ℝ => z) (ν.restrict {z : ℝ | 1 < ‖z‖ₑ ∧ ‖z‖ₑ ≤ H}) := by
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have h := bandMoment_le ν 1 hq H
  simp only [bandMoment, ENNReal.rpow_one] at h
  exact lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (le_max_right _ _) hfin) hl) h)

/-- The drift part of (2.12), with arbitrary drift b and either sign of jumps. -/
theorem cutDrift_le (ν : Measure ℝ) (b : ℝ) (hq : 0 < q) (H : ℝ≥0∞) :
    ‖cutDrift ν b H‖ₑ ≤ ‖b‖ₑ + H ^ (max (1 - q) 0) * largeMoment ν q := by
  have h := bandMoment_le ν 1 hq H
  simp only [bandMoment, ENNReal.rpow_one] at h
  exact (eNorm_add_le b _).trans (add_le_add le_rfl
    ((eNorm_integral_le_lintegral_eNorm fun z : ℝ => z).trans h))

variable {E : Type*} [NormedAddCommGroup E] {M : ℝ≥0} {k : ℝ}

/-- The spatial cutoff h_M(y) of the paper. -/
noncomputable def spatialCutoff (M : ℝ≥0) (k : ℝ) (y : E) : ℝ≥0∞ :=
  (M : ℝ≥0∞) * (1 + ‖y‖ₑ) ^ k

lemma spatialCutoff_ge_one (hM : 1 ≤ M) (hk : 0 < k) (y : E) :
    1 ≤ spatialCutoff M k y :=
  one_le_mul_of_one_le_of_one_le (ENNReal.one_le_coe_iff.mpr hM)
    (ENNReal.one_le_rpow le_self_add hk)

lemma spatialCutoff_ne_top (M : ℝ≥0) (hk : 0 < k) (y : E) :
    spatialCutoff M k y ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg hk.le
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, eNorm_ne_top⟩))

lemma spatial_growth (M : ℝ≥0) (hk : 0 < k) (hr : 0 ≤ r) (A B : ℝ≥0∞) (y : E) :
    A + spatialCutoff M k y ^ r * B ≤
      (A + (M : ℝ≥0∞) ^ r * B) * (1 + ‖y‖ₑ) ^ (k * r) := by
  have hpow : 1 ≤ (1 + ‖y‖ₑ) ^ (k * r) := by
    simpa using ENNReal.rpow_le_rpow_of_exponent_le
      (show 1 ≤ 1 + ‖y‖ₑ from le_self_add) (mul_nonneg hk.le hr)
  unfold spatialCutoff
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr, ← ENNReal.rpow_mul, add_mul]
  exact add_le_add (le_mul_of_one_le_right' hpow) (le_of_eq (by ac_rfl))

/-- The exact spatial powers in (2.12), including the case p = q. -/
theorem spatial_cutoff_bounds (ν : Measure ℝ) (b : ℝ) (hq : 0 < q) (hqp : q ≤ p)
    (hM : 1 ≤ M) (hk : 0 < k) (y : E) :
    cutMoment ν p (spatialCutoff M k y) ≤
      (smallMoment ν p + (M : ℝ≥0∞) ^ (p - q) * largeMoment ν q) *
        (1 + ‖y‖ₑ) ^ (k * (p - q)) ∧
    ‖cutDrift ν b (spatialCutoff M k y)‖ₑ ≤
      (‖b‖ₑ + (M : ℝ≥0∞) ^ (max (1 - q) 0) * largeMoment ν q) *
        (1 + ‖y‖ₑ) ^ (k * max (1 - q) 0) := by
  exact ⟨(cutMoment_le ν hq hqp (spatialCutoff_ge_one hM hk y)).trans
    (spatial_growth M hk (sub_nonneg.mpr hqp) _ _ y),
    (cutDrift_le ν b hq _).trans (spatial_growth M hk (le_max_right _ _) _ _ y)⟩

/-- The constants in both inequalities are finite under (1.3). -/
theorem spatial_constants_ne_top (b : ℝ) (M : ℝ≥0) (hqp : q ≤ p)
    (hs : smallMoment ν p ≠ ∞) (hl : largeMoment ν q ≠ ∞) :
    smallMoment ν p + (M : ℝ≥0∞) ^ (p - q) * largeMoment ν q ≠ ∞ ∧
    ‖b‖ₑ + (M : ℝ≥0∞) ^ (max (1 - q) 0) * largeMoment ν q ≠ ∞ :=
  ⟨ENNReal.add_ne_top.mpr ⟨hs, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hqp) ENNReal.coe_ne_top) hl⟩,
   ENNReal.add_ne_top.mpr ⟨eNorm_ne_top, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (le_max_right _ _) ENNReal.coe_ne_top) hl⟩⟩

/-- Tail intensity at the spatial cutoff, before integrating in y. -/
theorem spatial_tail_le (ν : Measure ℝ) (hq : 0 < q) (hM : 1 ≤ M)
    (hk : 0 < k) (y : E) :
    ν {z : ℝ | spatialCutoff M k y < ‖z‖ₑ} ≤
      (M : ℝ≥0∞) ^ (-q) * (1 + ‖y‖ₑ) ^ (-(k * q)) * largeMoment ν q := by
  refine (tail_le ν hq (spatialCutoff_ge_one hM hk y) (spatialCutoff_ne_top M hk y)).trans_eq ?_
  have hM' : 1 ≤ (M : ℝ≥0∞) := ENNReal.one_le_coe_iff.mpr hM
  have h₀ := (zero_lt_one.trans_le (ENNReal.one_le_rpow hM' hq)).ne'
  have h₁ : (M : ℝ≥0∞) ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.coe_ne_top
  unfold spatialCutoff
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ← ENNReal.rpow_mul, ENNReal.mul_inv (.inl h₀) (.inl h₁), ENNReal.rpow_neg, ENNReal.rpow_neg]

end LevySHE
