module

public import LevySHE.Rate
public import LevySHE.Shape

@[expose] public section

open LevyIntegration

/-!
# Uniform kernel bounds for the two terms in the stochastic convolution
-/
open MeasureTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace LevySHE

variable {d : ℕ} {S p β c l : ℝ}

def Dominates (d : ℕ) (S : ℝ) (H K : ST d → ST d → ℝ≥0∞) (R : ℝ≥0∞) : Prop :=
  Measurable (Function.uncurry K) ∧
  (∀ᵐ x ∂window d S, ∀ᵐ y ∂window d S, H x y ≤ K x y) ∧
  (∀ᵐ x ∂window d S, (∫⁻ y, K x y ∂window d S) ≤ R) ∧
  (∀ᵐ y ∂window d S, (∫⁻ x, K x y ∂window d S) ≤ R)

theorem uniform_bounds {H : ℝ → ST d → ST d → ℝ≥0∞}
    (hp : 0 < p) (hz : (d:ℝ)*(p-1)/2 + β/2 < 1)
    (hc : 0 < c) (C : ℝ≥0)
    (hh : ∀ l : ℝ, ∀ᵐ x ∂window d S, ∀ᵐ y ∂window d S,
      H l x y ≤ (C:ℝ≥0∞) * shape d p β c l x y) :
    ∃ J : ℝ≥0, ∀ l : ℝ, 0 < l → ∃ K,
      Dominates d S (H l) K (J * timeMass S p ((d:ℝ)*(p-1)/2 + β/2) l) := by
  let b := (Real.pi / c)^((d:ℝ)/2)
  refine ⟨C * b.toNNReal, fun l hl =>
    ⟨fun x y => (C:ℝ≥0∞) * shape d p β c l x y, ?_, hh l, ?_, ?_⟩⟩
  · exact measurable_const.mul (measurable_shape d p β c l)
  · filter_upwards [shape_row (S := S) hp hc hl hz] with x hx
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ENNReal.coe_mul,
      mul_assoc]
    exact mul_le_mul' le_rfl hx
  · filter_upwards [shape_column (S := S) hp hc hl hz] with y hy
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ENNReal.coe_mul,
      mul_assoc]
    exact mul_le_mul' le_rfl hy

end LevySHE
