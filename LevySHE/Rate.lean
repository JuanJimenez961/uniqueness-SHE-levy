module

public import LevySHE.Temporal

@[expose] public section

open LevyIntegration

/-! # Contraction rate for the jump and drift operators -/

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace LevySHE

/-- Time integral of the damped kernel. -/
noncomputable def timeMass (S p ζ l : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∫ r in Ioo (0 : ℝ) S, Real.exp (-p * l * r) * r ^ (-ζ))

/-- The drift estimate uses the row bound to the power p - 1 and the
column bound to the power one. Both bounds have the same value here. -/
noncomputable def operatorRate (S p ζ ℓ : ℝ) (J V : ℝ≥0) (l : ℝ) : ℝ≥0∞ :=
  if 1 ≤ p then
    (2 : ℝ≥0∞) ^ (p - 1) * (↑J * timeMass S p ζ l +
      (↑V * timeMass S 1 (ℓ / 2) l) ^ (p - 1) * (↑V * timeMass S 1 (ℓ / 2) l))
  else ↑J * timeMass S p ζ l

theorem timeMass_tendsto_zero (S : ℝ) {p ζ : ℝ} (hp : 0 < p) (hz : ζ < 1) :
    Tendsto (timeMass S p ζ) atTop (𝓝 0) := by
  unfold timeMass
  simpa only [ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (temporal_tendsto_zero S hp hz)

theorem operatorRate_tendsto_zero (S : ℝ) {p ζ ℓ : ℝ}
    (hp : 0 < p) (hz : ζ < 1) (he : 1 ≤ p → ℓ < 2) (J V : ℝ≥0) :
    Tendsto (operatorRate S p ζ ℓ J V) atTop (𝓝 0) := by
  have hj := ENNReal.Tendsto.const_mul (a := (J : ℝ≥0∞))
    (timeMass_tendsto_zero S hp hz) (.inr ENNReal.coe_ne_top)
  unfold operatorRate
  by_cases hp1 : 1 ≤ p
  · have hℓ : ℓ / 2 < 1 := by linarith [he hp1]
    have hv : Tendsto (fun l => (V : ℝ≥0∞) * timeMass S 1 (ℓ / 2) l) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (V : ℝ≥0∞))
        (timeMass_tendsto_zero S zero_lt_one hℓ) (.inr ENNReal.coe_ne_top)
    have hpow := ((ENNReal.continuous_rpow_const (y := p - 1)).tendsto 0).comp hv
    have hvp := ENNReal.Tendsto.mul hpow (.inr ENNReal.zero_ne_top) hv
      (.inr (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp1) ENNReal.zero_ne_top))
    have h2 : (2 : ℝ≥0∞) ^ (p - 1) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp1) (by simp)
    simpa only [hp1, ite_true, Function.comp_def, mul_zero, add_zero] using
      ENNReal.Tendsto.const_mul (hj.add hvp) (.inr h2)
  · simpa only [hp1, ite_false, mul_zero] using hj

/-- For each finite Lipschitz constant the operator contracts for all
sufficiently large time weights. -/
theorem operatorRate_eventually_small (S : ℝ) {p ζ ℓ : ℝ}
    (hp : 0 < p) (hz : ζ < 1) (he : 1 ≤ p → ℓ < 2) (J V L : ℝ≥0) :
    ∀ᶠ l : ℝ in atTop, operatorRate S p ζ ℓ J V l * (L : ℝ≥0∞) ^ p < 1 := by
  have ht := operatorRate_tendsto_zero S hp hz he J V
  have hL : (L : ℝ≥0∞) ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.coe_ne_top
  exact (ENNReal.Tendsto.mul_const ht (.inr hL)).eventually_lt_const (by simp)

end LevySHE
