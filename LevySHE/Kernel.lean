module

public import LevySHE.Shape
public import LevySHE.Majorant

@[expose] public section

open LevyIntegration

/-!
# The weighted kernel with a spatial mark

The same estimate applies to the jump moment and the drift. The constants
are uniform in the exponential damping parameter l.
-/

open MeasureTheory Set Real
open scoped ENNReal NNReal

noncomputable section

namespace LevySHE

/-- The heat kernel conjugated by the time-space weight, extended by zero
outside the region of positive time lag. -/
def ratio (d : ℕ) (W : HeatWindow) (l : ℝ) (x y : ST d) : ℝ≥0∞ :=
  if y.1 < x.1 then
    ENNReal.ofReal (heatWeight d W.R W.κ l x.1 x.2 /
      heatWeight d W.R W.κ l y.1 y.2 * heat d (x.1-y.1) (x.2-y.2))
  else 0

def markedKernel (d : ℕ) (W : HeatWindow) (p l : ℝ) (m : Space d → ℝ≥0∞) (x y : ST d) : ℝ≥0∞ :=
  ratio d W l x y ^ p * m y.2

theorem marked_le_shape {d : ℕ} {p β : ℝ} {m : Space d → ℝ≥0∞} {B : ℝ≥0∞}
    (W : HeatWindow) (hp : 0 < p) (hβ : 0 ≤ β) (hB : B ≠ ∞)
    (hm : ∀ y, m y ≤ B * (1 + ‖y‖ₑ)^β) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ≥0, ∀ l : ℝ, ∀ᵐ x ∂window d W.S, ∀ᵐ y ∂window d W.S,
      markedKernel d W p l m x y ≤ (C:ℝ≥0∞) * shape d p β c l x y := by
  obtain ⟨c, hc, C, h⟩ := weighted_pointwise_bound d W hp hβ
  have hmem : ∀ᵐ z ∂window d W.S, z.1 ∈ Ioo 0 W.S := by
    rw [window_eq]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  refine ⟨c, hc, B.toNNReal * C, ?_⟩
  intro l
  filter_upwards [hmem] with x hx
  filter_upwards [hmem] with y hy
  by_cases ht : y.1 < x.1
  · have hwx : 0 < heatWeight d W.R W.κ l x.1 x.2 :=
      heatWeight_pos d (W.variance_pos hx.2.le) _
    have hwy : 0 < heatWeight d W.R W.κ l y.1 y.2 :=
      heatWeight_pos d (W.variance_pos hy.2.le) _
    have hr := mul_pos (div_pos hwx hwy) (heat_pos d (sub_pos.mpr ht) (x.2-y.2))
    have H := ENNReal.ofReal_le_ofReal (h l x.1 y.1 hy.1.le ht hx.2.le x.2 y.2)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
      ← ENNReal.ofReal_rpow_of_nonneg hr.le hp.le,
      ← ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ 1 + ‖y.2‖ by positivity) hβ,
      ENNReal.ofReal_add zero_le_one (norm_nonneg _), ENNReal.ofReal_one,
      ofReal_norm, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal] at H
    unfold markedKernel ratio shape
    rw [ite_eq_left ht, ite_eq_left ht, ENNReal.coe_mul, ENNReal.coe_toNNReal hB]
    refine (mul_le_mul' le_rfl (hm y.2)).trans ?_
    rw [mul_left_comm _ B, mul_assoc B]
    exact mul_le_mul' le_rfl H
  · simp [markedKernel, ratio, ht, ENNReal.zero_rpow_of_pos hp]

end LevySHE
