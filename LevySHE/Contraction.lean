module

public import LevySHE.Operator
public import LevySHE.DriftIntegral

@[expose] public section

open LevyIntegration

/-!
# Contraction of the localized difference

The residual is the actual difference of the fields on D with the explicit
drift removed when p ≥ 1. It is zero outside D.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace LevySHE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ν : Measure ℝ} {b p q k l : ℝ} {W : HeatWindow} {n : ℕ}
  {D : Set (ST d × Ω)} {U F : Field d Ω}

def residual (ν : Measure ℝ) (b : ℝ) (n : ℕ) (S p k : ℝ)
    (D : Set (ST d × Ω)) (U F : Field d Ω) : Field d Ω :=
  if 1 ≤ p then U - D.indicator (driftField ν b n S k F) else U

theorem stopped_drift_bound (P : Measure Ω) (ν : Measure ℝ) (b : ℝ)
    (n : ℕ) (W : HeatWindow) (k l : ℝ) (F : Field d Ω) (D : Set (ST d × Ω))
    {K : ST d → ST d → ℝ≥0∞} {R : ℝ≥0∞}
    (hK : Dominates d W.S (driftKernel d ν b n W k l) K R) :
    ∀ᵐ z ∂(window d W.S).prod P,
      ‖weight d W l z * D.indicator (driftField ν b n W.S k F) z‖ₑ ≤
        ∫⁻ y, K z.1 y * ‖weight d W l (y,z.2) * F (y,z.2)‖ₑ ∂window d W.S := by
  filter_upwards [driftField_le ν b n W k l F P,
    Measure.quasiMeasurePreserving_fst.ae hK.2.1] with z hz hk
  by_cases hd : z ∈ D
  · rw [Set.indicator_of_mem hd]
    refine hz.trans (lintegral_mono_ae ?_)
    filter_upwards [hk] with y hy
    exact mul_le_mul' hy le_rfl
  · simp [Set.indicator_of_notMem hd]

/-- The pointwise jump inequality is required only for finite energy input.
The proof below chooses the time damping parameter after fixing the cutoff. -/
theorem contraction [IsProbabilityMeasure P] [SFinite ν]
    (hc : Chong d ν b p q) (hn : 1 ≤ n)
    (hk : (d:ℝ)/q < k) (hz : (d:ℝ)*(p-1)/2 + k*(p-q)/2 < 1)
    (he : 1 ≤ p → k*max (1-q) 0 < 2)
    (hD : MeasurableSet D) (hU : Measurable U) (hF : Measurable F)
    (hjump : ∃ B : ℝ≥0, ∀ l : ℝ, 0 < l →
      energy ((window d W.S).prod P) (weight d W l) p F ≠ ∞ →
      JumpEstimate P ν n W p k B l F (residual ν b n W.S p k D U F))
    (L : ℝ≥0) :
    ∃ l : ℝ, 0 < l ∧ ∃ ε : ℝ≥0∞, ε * (L : ℝ≥0∞) ^ p < 1 ∧
      (energy ((window d W.S).prod P) (weight d W l) p F ≠ ∞ →
      energy ((window d W.S).prod P) (weight d W l) p U ≤
        ε * energy ((window d W.S).prod P) (weight d W l) p F) := by
  obtain ⟨B,hB⟩ := hjump
  obtain ⟨J,hJ⟩ := hc.jump_bounds hn W hk hz B
  obtain ⟨V,hV⟩ := hc.drift_bounds hn W hk he
  obtain ⟨l,hl,hs⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (operatorRate_eventually_small W.S hc.hp hz he J V L)).exists
  refine ⟨l,hl,_,hs,fun hf => ?_⟩
  obtain ⟨K,hK⟩ := hJ l hl
  have hpoint := (hB l hl hf).majorize hK
  by_cases hp1 : 1 ≤ p
  · obtain ⟨G,hG⟩ := hV l hl hp1
    have hv := (measurable_driftField ν b n W.S k hF).indicator hD
    rw [residual, ite_eq_left hp1] at hpoint
    have hout := convolution_energy_bound hp1 (measurable_weight d W l) hF
      (hU.sub hv) hv hK.1 hK.2.2.2 hpoint hG.1 hG.2.2.1 hG.2.2.2
      (stopped_drift_bound P ν b n W k l F D hG)
    rw [sub_add_cancel] at hout
    rwa [operatorRate, ite_eq_left hp1]
  · rw [residual, ite_eq_right hp1] at hpoint
    rw [operatorRate, ite_eq_right hp1]
    exact jump_energy_bound (measurable_weight d W l) hF hU hK.1 hK.2.2.2 hpoint

end LevySHE
