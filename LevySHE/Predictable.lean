module

public import LevyIntegration.Predictable
public import LevySHE.Admissible

@[expose] public section

open LevyIntegration

open MeasureTheory Set
open scoped NNReal
namespace LevySHE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The heat integrand at a fixed terminal point is predictable. -/
theorem Noise.Predictable.integrand {ξ : Noise d P} {σ : ℝ → ℝ} {u : Field d Ω}
    (hu : ξ.Predictable u) (hσ : Measurable σ) (t : ℝ) (x : Space d) :
    ξ.Predictable (LevySHE.integrand σ u t x) := by
  refine ⟨measurable_integrand hσ hu.measurable t x, ?_⟩
  have hp := hu.predictable
  rw [← BorelSpace.measurable_eq] at hp ⊢
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  have hs : Measurable (fun z : (ℝ≥0 × Ω) × Space d => (z.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_fst)
  have hm := measurable_integrand (u := fun z : ST d × ℝ => z.2) hσ measurable_snd t x
  exact hm.comp ((hs.prodMk measurable_snd).prodMk hp)

end LevySHE
