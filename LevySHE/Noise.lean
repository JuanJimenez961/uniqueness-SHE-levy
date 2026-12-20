module

public import LevyIntegration.Noise

@[expose] public section

/-!
These abbreviations keep the notation for the noise and predictable fields
in the application. Both definitions reduce to the library types.
-/

open MeasureTheory
namespace LevySHE

abbrev Noise (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :=
  LevyIntegration.Noise d P

abbrev Noise.Predictable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ξ : Noise d P) (u : LevyIntegration.Field d Ω) :=
  LevyIntegration.Noise.Predictable ξ u

end LevySHE
