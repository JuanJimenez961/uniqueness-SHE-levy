module

public import LevySHE.Bounds
public import LevySHE.Kernel
public import LevySHE.DriftProduct

@[expose] public section

open LevyIntegration

/-!
# Estimates for the spatially truncated operator

Only the pointwise jump estimate involves stochastic integration.
All constants in the kernel bounds are independent of l.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace LevySHE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ν : Measure ℝ} {b p q k l : ℝ} {W : HeatWindow} {n : ℕ}

def jumpKernel (d : ℕ) (ν : Measure ℝ) (n : ℕ) (W : HeatWindow) (p k : ℝ) (B : ℝ≥0) (l : ℝ) :=
  markedKernel d W p l (fun y => B * cutMoment ν p (spatialCutoff n k y))

def driftKernel (d : ℕ) (ν : Measure ℝ) (b : ℝ) (n : ℕ) (W : HeatWindow) (k l : ℝ) :=
  markedKernel d W 1 l (fun y => ‖cutDrift ν b (spatialCutoff n k y)‖ₑ)

theorem Chong.jump_bounds (hc : Chong d ν b p q) (hn : 1 ≤ n) (W : HeatWindow)
    (hk : (d:ℝ)/q < k) (hz : (d:ℝ)*(p-1)/2 + k*(p-q)/2 < 1) (B : ℝ≥0) :
    ∃ J : ℝ≥0, ∀ l : ℝ, 0 < l → ∃ K,
      Dominates d W.S (jumpKernel d ν n W p k B l) K
        (J * timeMass W.S p ((d:ℝ)*(p-1)/2 + k*(p-q)/2) l) := by
  have hk' := (div_nonneg (Nat.cast_nonneg _) hc.hq.le).trans_lt hk
  have hn' : 1 ≤ (n : ℝ≥0) := by exact_mod_cast hn
  have hfin := (spatial_constants_ne_top b n hc.hqp hc.hs hc.hl).1
  obtain ⟨c,hc',C,h⟩ := marked_le_shape (d := d)
    (m := fun y => (B : ℝ≥0∞) * cutMoment ν p (spatialCutoff n k y))
    W hc.hp (mul_nonneg hk'.le (sub_nonneg.mpr hc.hqp))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin (a := B)) (by
      intro y
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (spatial_cutoff_bounds ν b hc.hq hc.hqp hn' hk' y).1)
  exact uniform_bounds hc.hp hz hc' C h

theorem Chong.drift_bounds (hc : Chong d ν b p q) (hn : 1 ≤ n) (W : HeatWindow)
    (hk : (d:ℝ)/q < k) (he : 1 ≤ p → k*max (1-q) 0 < 2) :
    ∃ V : ℝ≥0, ∀ l : ℝ, 0 < l → 1 ≤ p → ∃ K,
      Dominates d W.S (driftKernel d ν b n W k l) K
        (V * timeMass W.S 1 (k*max (1-q) 0 / 2) l) := by
  by_cases hp1 : 1 ≤ p
  · have hk' := (div_nonneg (Nat.cast_nonneg _) hc.hq.le).trans_lt hk
    have hn' : 1 ≤ (n : ℝ≥0) := by exact_mod_cast hn
    have hfin := (spatial_constants_ne_top b n hc.hqp hc.hs hc.hl).2
    obtain ⟨c,hc',C,h⟩ := marked_le_shape (d := d)
      (m := fun y => ‖cutDrift ν b (spatialCutoff n k y)‖ₑ) W zero_lt_one
      (mul_nonneg hk'.le (le_max_right (1-q) 0)) hfin
      (fun y => (spatial_cutoff_bounds ν b hc.hq hc.hqp hn' hk' y).2)
    have hz : (d:ℝ)*(1-1)/2 + k*max (1-q) 0/2 < 1 := by linarith [he hp1]
    obtain ⟨V,hV⟩ := uniform_bounds (H := driftKernel d ν b n W k) zero_lt_one hz hc' C h
    simp only [sub_self, mul_zero, zero_div, zero_add] at hV
    exact ⟨V, fun l hl _ => hV l hl⟩
  · exact ⟨0,fun _ _ h => (hp1 h).elim⟩

/-- The local jump bound before integration in time and space. -/
def JumpEstimate (P : Measure Ω) (ν : Measure ℝ) (n : ℕ) (W : HeatWindow) (p k : ℝ) (B : ℝ≥0)
    (l : ℝ) (F Z : Field d Ω) : Prop :=
  ∀ᵐ x ∂window d W.S, (∫⁻ ω, ‖weight d W l (x,ω) * Z (x,ω)‖ₑ ^ p ∂P) ≤
    ∫⁻ y, jumpKernel d ν n W p k B l x y *
      (∫⁻ ω, ‖weight d W l (y,ω) * F (y,ω)‖ₑ ^ p ∂P) ∂window d W.S

theorem JumpEstimate.majorize {F Z : Field d Ω} {B : ℝ≥0}
    (h : JumpEstimate P ν n W p k B l F Z)
    {K : ST d → ST d → ℝ≥0∞} {C : ℝ≥0∞}
    (hK : Dominates d W.S (jumpKernel d ν n W p k B l) K C) :
    ∀ᵐ x ∂window d W.S, (∫⁻ ω, ‖weight d W l (x,ω) * Z (x,ω)‖ₑ ^ p ∂P) ≤
      ∫⁻ y, K x y * (∫⁻ ω, ‖weight d W l (y,ω) * F (y,ω)‖ₑ ^ p ∂P) ∂window d W.S := by
  filter_upwards [h, hK.2.1] with x hx hxy
  refine hx.trans (lintegral_mono_ae ?_)
  filter_upwards [hxy] with y hy
  exact mul_le_mul' hy le_rfl

end LevySHE
