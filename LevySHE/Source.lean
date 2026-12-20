module

public import LevyIntegration.Stopping
public import LevySHE.Window

@[expose] public section

open LevyIntegration

/-!
# Stopping the characteristic and estimating the source

A countable union of initial intervals suffices. No integrability in
expectation is assumed for the unstopped field.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace LevySHE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The Gaussian compensates the inverse factor in terminalKernel.
For the part containing A it suffices to use exp(-b|y|²) ≤ 1. -/
def source (P : Measure Ω) (A : ST d × Ω → ℝ≥0∞) (b : ℝ) (n : ℕ) (y : ST d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-b * ‖y.2‖^2)) +
    ∫⁻ ω, (beforeLevel A n).indicator A (y,ω) ∂P

theorem measurable_source [IsProbabilityMeasure P] {A : ST d × Ω → ℝ≥0∞}
    (hA : Measurable A) (b : ℝ) (n : ℕ) :
    Measurable (source P A b n) :=
  Measurable.add (by fun_prop) (hA.indicator (measurable_beforeLevel hA n)).lintegral_prod_right'

theorem source_finite [IsProbabilityMeasure P] {A : ST d × Ω → ℝ≥0∞}
    (hA : Measurable A) {b : ℝ} (hb : 0 < b) (n : ℕ) (S : ℝ) :
    (∫⁻ y, source P A b n y ∂window d S) ≠ ∞ := by
  have hm := hA.indicator (measurable_beforeLevel hA n)
  unfold source
  rw [lintegral_add_left (show Measurable (fun y : ST d => ENNReal.ofReal (Real.exp (-b * ‖y.2‖^2))) by fun_prop)]
  refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
  · have hf := aux_finite d P S hb (show (0:ℝ) < 1 by norm_num)
    rw [lintegral_prod _ ((measurable_aux d b).eNorm.pow_const _).aemeasurable] at hf
    simpa [aux, Real.eNorm_eq_ofReal (Real.exp_pos _).le] using hf
  · rw [← lintegral_prod _ hm.aemeasurable, lintegral_prod_symm _ hm.aemeasurable]
    refine ne_top_of_le_ne_top (show (∫⁻ _ : Ω, (n : ℝ≥0∞) ∂P) ≠ ∞ by simp) ?_
    apply lintegral_mono
    intro ω
    have h : MeasurableSet {y | (y,ω) ∈ beforeLevel A n} :=
      (measurable_beforeLevel hA n).preimage (measurable_id.prodMk measurable_const)
    have hs := stopped_mass A n S ω
    rw [← lintegral_indicator h] at hs
    exact hs
end LevySHE
