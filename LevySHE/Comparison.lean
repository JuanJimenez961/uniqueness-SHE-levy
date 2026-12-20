module

public import LevySHE.Marks

@[expose] public section

open LevyIntegration

/-!
# Chong's assumptions and the stopped mark estimate

The dimensions enter only through the exponent restrictions and the
comparison of truncated moments. In dimension one the comparison drops
out and the exponent for the stopped mark estimate is two.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace LevySHE

/-- The moment, exponent and drift conditions surrounding (1.3). -/
structure Chong (d : ℕ) (ν : Measure ℝ) (b p q : ℝ) : Prop where
  hd : 0 < d
  hp : 0 < p
  hp2 : p ≤ 2
  hsub : p < 1 + 2 / (d : ℝ)
  hchong : p / (2 + 2 / (d : ℝ) - p) < q
  hqp : q ≤ p
  hs : smallMoment ν p ≠ ∞
  hl : largeMoment ν q ≠ ∞
  hb : p < 1 → b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ν

/-- Only dimensions two and above require an extra assumption. -/
def Comparison (d : ℕ) (ν : Measure ℝ) (p : ℝ) : Prop :=
  2 ≤ d → ∃ a : ℝ, p ≤ a ∧ a < 1 + 2 / (d : ℝ) ∧
    ∃ C : ℝ≥0, MomentComparison ν a C

theorem comparison_one (ν : Measure ℝ) (p : ℝ) : Comparison 1 ν p := by
  intro h
  norm_num at h

variable {d : ℕ} {ν : Measure ℝ} {b p q : ℝ}

theorem Chong.hq (hc : Chong d ν b p q) : 0 < q :=
  (chong_exponent_margin (by exact_mod_cast hc.hd) hc.hp hc.hsub hc.hchong).1

theorem Chong.jumpMoment_finite (hc : Chong d ν b p q) :
    jumpMoment ν p 1 ≠ ∞ :=
  jumpMoment_one_ne_top hc.hp hc.hq hc.hs hc.hl

/-- The ordinary integral in the drift convention is absolutely convergent. -/
theorem Chong.small_drift_integrable (hc : Chong d ν b p q) (hp : p < 1) :
    Integrable (fun z : ℝ => z) (ν.restrict {z : ℝ | ‖z‖ₑ ≤ 1}) := by
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hc.hs)
  apply setLIntegral_mono (measurable_id.eNorm.pow_const p)
  intro z hz
  simpa only [ENNReal.rpow_one, id_eq] using ENNReal.rpow_le_rpow_of_exponent_ge
    (show ‖z‖ₑ ≤ 1 from hz) hp.le

theorem Chong.exists_comparison (hc : Chong d ν b p q) (hM : Comparison d ν p) :
    ∃ a : ℝ, p ≤ a ∧ a ≤ 2 ∧ a < 1 + 2 / (d : ℝ) ∧
      ∃ C : ℝ≥0, MomentComparison ν a C := by
  by_cases hd : 2 ≤ d
  · obtain ⟨a, hpa, hsub, C, hC⟩ := hM hd
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hd' : (0 : ℝ) < d := by linarith
    have hle : (2 : ℝ) / d ≤ 1 := (div_le_one hd').mpr h2
    exact ⟨a, hpa, by linarith, hsub, C, hC⟩
  · have h1 : d = 1 := by have := hc.hd; omega
    exact ⟨2, hc.hp2, le_rfl, by norm_num [h1], 1, momentComparison_two ν⟩

/-- The moment over those marks left after cutting |hz| at m. -/
noncomputable def scaledCutMoment (ν : Measure ℝ) (a h : ℝ) (m : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z in {z : ℝ | ‖h * z‖ₑ ≤ m}, ‖h * z‖ₑ ^ a ∂ν

theorem scaledCutMoment_le (ν : Measure ℝ) {a : ℝ} (ha : 0 < a)
    (h : ℝ) {m : ℝ≥0∞} (hm : 1 ≤ m) :
    scaledCutMoment ν a h m ≤ m ^ a * scaledMoment ν a h := by
  have hmeas : Measurable (fun z : ℝ => (min 1 ‖h * z‖ₑ) ^ a) := by fun_prop
  unfold scaledCutMoment scaledMoment
  rw [← lintegral_const_mul _ hmeas]
  refine le_trans ?_ (setLIntegral_le_lintegral {z : ℝ | ‖h * z‖ₑ ≤ m} _)
  apply setLIntegral_mono (measurable_const.mul hmeas)
  intro z hz
  change ‖h * z‖ₑ ^ a ≤ m ^ a * (min 1 ‖h * z‖ₑ) ^ a
  rcases le_total ‖h * z‖ₑ 1 with hle | hge
  · rw [min_eq_right hle]
    exact le_mul_of_one_le_left' (ENNReal.one_le_rpow hm ha)
  · rw [min_eq_left hge, ENNReal.one_rpow, mul_one]
    exact ENNReal.rpow_le_rpow hz ha.le

/-- The truncated mark estimate (2.8) under the comparison hypothesis. -/
theorem Chong.exists_scaled_cutoff (hc : Chong d ν b p q) (hM : Comparison d ν p) :
    ∃ a : ℝ, p ≤ a ∧ a ≤ 2 ∧ a < 1 + 2 / (d : ℝ) ∧
      ∃ C : ℝ≥0, jumpMoment ν p 1 ≠ ∞ ∧
        ∀ (h : ℝ) (m : ℝ≥0∞), 1 ≤ m →
          scaledCutMoment ν a h m ≤
            m ^ a * (jumpMoment ν p 1 + C * scaledMoment ν 2 h) := by
  obtain ⟨a, hpa, ha2, hsub, C, hC⟩ := hc.exists_comparison hM
  refine ⟨a, hpa, ha2, hsub, C, hc.jumpMoment_finite, ?_⟩
  intro h m hm
  exact (scaledCutMoment_le ν (hc.hp.trans_le hpa) h hm).trans
    (mul_le_mul' le_rfl (scaledMoment_le hc.hp hpa hC h))

/-- The one-dimensional estimate uses only the truncated second moment. -/
theorem Chong.scaled_cutoff_one (hc : Chong 1 ν b p q) (h : ℝ) {m : ℝ≥0∞}
    (hm : 1 ≤ m) :
    jumpMoment ν p 1 ≠ ∞ ∧
    scaledCutMoment ν 2 h m ≤ m ^ (2 : ℝ) * scaledMoment ν 2 h :=
  ⟨hc.jumpMoment_finite, scaledCutMoment_le ν (by norm_num) h hm⟩

/-- Finiteness of the second truncated scaled moment uses only Chong's moments. -/
theorem Chong.scaledMoment_two_finite (hc : Chong d ν b p q) (h : ℝ) :
    scaledMoment ν 2 h ≠ ∞ := by
  let c := 1 + ‖h‖ₑ
  have hc1 : 1 ≤ c := le_self_add
  have hct : c ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, eNorm_ne_top⟩
  have hct' := ENNReal.rpow_ne_top_of_nonneg hc.hp.le hct
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hct' hc.jumpMoment_finite) ?_
  unfold scaledMoment jumpMoment
  rw [← lintegral_const_mul' _ _ hct']
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hc.hp.le]
  refine (ENNReal.rpow_le_rpow_of_exponent_ge (min_le_left _ _) hc.hp2).trans ?_
  apply ENNReal.rpow_le_rpow _ hc.hp.le
  rw [eNorm_mul, mul_min_of_nonneg _ _ (show 0 ≤ c from bot_le), mul_one]
  exact min_le_min hc1 (mul_le_mul' le_add_self le_rfl)

/-- A common exponent yields finite stopped moments for all finite cutoffs. -/
theorem Chong.exists_finite_scaled_cutoff (hc : Chong d ν b p q) (hM : Comparison d ν p) :
    ∃ a : ℝ, p ≤ a ∧ a ≤ 2 ∧ a < 1 + 2 / (d : ℝ) ∧
      ∀ (h : ℝ) (m : ℝ≥0∞), 1 ≤ m → m ≠ ∞ → scaledCutMoment ν a h m ≠ ∞ := by
  obtain ⟨a, hpa, ha2, hsub, C, hj, hbound⟩ := hc.exists_scaled_cutoff hM
  refine ⟨a, hpa, ha2, hsub, ?_⟩
  intro h m hm hmt
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (hc.hp.le.trans hpa) hmt)
    (ENNReal.add_ne_top.mpr ⟨hj, ENNReal.mul_ne_top ENNReal.coe_ne_top
      (hc.scaledMoment_two_finite h)⟩)) (hbound h m hm)

end LevySHE
