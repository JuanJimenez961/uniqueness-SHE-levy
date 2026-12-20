module

public import LevySHE.Localization
public import LevyIntegration.Scalar

@[expose] public section

open LevyIntegration

/-! # The past of a point in the active region -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace LevySHE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {W : HeatWindow} {f g Y : Field d Ω}

def event (ξ : Noise d P) (T k : ℝ) (f g : Field d Ω) (n : ℕ) (x : ST d) : Set Ω :=
  {ω | (x,ω) ∈ active ξ T k id f g n}

theorem ConvolutionPair.test_pred (pair : ConvolutionPair ξ W f g Y) :
    ξ.Predictable (test W.T id f - test W.T id g) :=
  (pair.first.integrand measurable_id _ _).sub (pair.second.integrand measurable_id _ _)

theorem ConvolutionPair.test_admissible (pair : ConvolutionPair ξ W f g Y) :
    ξ.admissible (test W.T id f - test W.T id g) :=
  Noise.admissible_sub (pair.first.integrand measurable_id _ _).measurable
    (pair.second.integrand measurable_id _ _).measurable pair.terminal₁ pair.terminal₂

theorem ConvolutionPair.event_measurable (pair : ConvolutionPair ξ W f g Y)
    (k : ℝ) (n : ℕ) (x : ST d) : MeasurableSet (event ξ W.T k f g n x) := by
  have h : MeasurableSet (active ξ W.T k id f g n) :=
    (measurable_beforeLevel (ξ.measurable_characteristic.comp pair.test_pred.measurable) n).inter
      (ξ.measurable_safe (pair.first.integrand measurable_id _ _)
        (pair.second.integrand measurable_id _ _) k n)
  exact h.preimage measurable_prodMk_left

theorem ConvolutionPair.event_past (pair : ConvolutionPair ξ W f g Y)
    (k : ℝ) (n : ℕ) (x : ST d) :
    ∀ᵐ ω ∂P, ω ∈ event ξ W.T k f g n x →
      (∀ y : ST d, y.1 < x.1 → (y,ω) ∈ active ξ W.T k id f g n) ∧
      ξ.N ω (Noise.rejected (test W.T id f) (test W.T id g) k n ω x.1) = 0 := by
  have h := ξ.ae_safe_iff (H := test W.T id f) (G := test W.T id g)
    (pair.first.integrand measurable_id _ _) (pair.second.integrand measurable_id _ _) k
  filter_upwards [h] with ω hω
  intro hE
  have he := (hω n x).mp hE.2
  refine ⟨fun y hy => ⟨?_, (hω n y).mpr ?_⟩, he⟩
  · obtain ⟨r,hr,hb⟩ := hE.1
    exact ⟨r,hy.trans hr,hb⟩
  · refine measure_mono_null ?_ he
    intro a ha
    exact ⟨⟨ha.1.1,ha.1.2.trans hy⟩,ha.2⟩

end LevySHE
