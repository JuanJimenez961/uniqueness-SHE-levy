module

public import Mathlib.MeasureTheory.Integral.Prod
public import LevySHE.Kernel

@[expose] public section

open LevyIntegration

/-! # Drift convolution for a spatially truncated jump measure -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace LevySHE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Convolution of the source with the heat kernel and the local drift. -/
def driftField (ν : Measure ℝ) (b : ℝ) (n : ℕ) (S k : ℝ)
    (F : Field d Ω) (z : ST d × Ω) : ℝ :=
  ∫ y : ST d, (if y.1 < z.1.1 then
    heat d (z.1.1 - y.1) (z.1.2 - y.2) * cutDrift ν b (spatialCutoff n k y.2) *
      F (y,z.2) else 0) ∂window d S

theorem measurable_cutDrift (ν : Measure ℝ) [SFinite ν] (b : ℝ) :
    Measurable (cutDrift ν b) := by
  have hm (H : ℝ≥0∞) : MeasurableSet {z : ℝ | 1 < ‖z‖ₑ ∧ ‖z‖ₑ ≤ H} :=
    (measurableSet_lt measurable_const measurable_id.eNorm).inter
      (measurableSet_le measurable_id.eNorm measurable_const)
  unfold cutDrift
  simp_rw [← integral_indicator (hm _)]
  apply measurable_const.add
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  exact Measurable.ite
    ((measurableSet_lt measurable_const measurable_snd.eNorm).inter
      (measurableSet_le measurable_snd.eNorm measurable_fst))
    measurable_snd measurable_const

theorem measurable_driftField (ν : Measure ℝ) [SFinite ν] (b : ℝ) (n : ℕ) (S k : ℝ)
    {F : Field d Ω} (hf : Measurable F) : Measurable (driftField ν b n S k F) := by
  unfold driftField
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
    ((Measurable.mul ?_ ((measurable_cutDrift ν b).comp ?_)).mul (hf.comp ?_)) measurable_const
  · unfold heat
    fun_prop
  · unfold spatialCutoff
    fun_prop
  · fun_prop

/-- The weighted drift is dominated pathwise by the positive integral operator
with mark given by the absolute truncated drift. -/
theorem driftField_le (ν : Measure ℝ) (b : ℝ) (n : ℕ) (W : HeatWindow) (k l : ℝ)
    (F : Field d Ω) (P : Measure Ω) :
    ∀ᵐ z ∂(window d W.S).prod P, ‖weight d W l z * driftField ν b n W.S k F z‖ₑ ≤
      ∫⁻ y, markedKernel d W 1 l (fun y => ‖cutDrift ν b (spatialCutoff n k y)‖ₑ) z.1 y *
        ‖weight d W l (y,z.2) * F (y,z.2)‖ₑ ∂window d W.S := by
  have hm : ∀ᵐ y ∂window d W.S, y.1 < W.S :=
    ae_restrict_mem (measurableSet_lt measurable_fst measurable_const)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm] with z hz
  unfold driftField
  rw [← integral_const_mul]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [hm] with y hy
  unfold markedKernel ratio weight
  rw [ENNReal.rpow_one]
  by_cases ht : y.1 < z.1.1
  · have hwx : 0 < heatWeight d W.R W.κ l z.1.1 z.1.2 :=
      heatWeight_pos d (W.variance_pos hz.le) _
    have hwy : 0 < heatWeight d W.R W.κ l y.1 y.2 :=
      heatWeight_pos d (W.variance_pos hy.le) _
    have hr := mul_pos (div_pos hwx hwy) (heat_pos d (sub_pos.mpr ht) (z.1.2-y.2))
    rw [ite_eq_left ht, ite_eq_left ht, ← Real.eNorm_eq_ofReal hr.le, ← eNorm_mul, ← eNorm_mul]
    apply le_of_eq
    congr 1
    field_simp
  · simp [ht]

end LevySHE
