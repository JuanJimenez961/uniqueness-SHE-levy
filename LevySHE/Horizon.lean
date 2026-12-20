module

public import LevySHE.Formulations
public import LevyIntegration.Process.Stopping

@[expose] public section

/-!
# Time domains of mild solutions

The finite-horizon theorem uses no continuation of a solution beyond T.
The version for solutions on all positive times follows by taking T = t.
-/

open LevyIntegration MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace LevySHE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {T t p q : ℝ} {g : InitialDataOn d T} {σ : ℝ → ℝ}
  {L : ℝ≥0} {u v : Field d Ω}

/-- Only the restriction of u to (0,T] must be predictable. Values stored
outside that interval are arbitrary, including nonmeasurable values. -/
structure DaniellMildOn (ξ : Noise d P) (g : InitialDataOn d T) (σ : ℝ → ℝ)
    (u : Field d Ω) : Prop where
  pred : ξ.Predictable (Noise.upTo T.toNNReal u)
  equation : ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d,
    ξ.Extension (integrand σ u t x) (fun ω => u ((t,x),ω) - g.evolve t x)

theorem DaniellMildThrough.onInterval (hu : DaniellMildThrough ξ g σ u) : DaniellMildOn ξ g σ u :=
  ⟨hu.pred.upTo _, hu.equation⟩

omit [MeasurableSpace Ω] in
private theorem upTo_eq (u : Field d Ω) (ht : 0 < t) (htT : t ≤ T) (x : Space d) (ω : Ω) :
    Noise.upTo T.toNNReal u ((t,x),ω) = u ((t,x),ω) :=
  Set.indicator_of_mem (show 0 < t ∧ t ≤ (T.toNNReal : ℝ) from
    ⟨ht, htT.trans (Real.le_coe_toNNReal _)⟩) _

/-- Zero extension changes neither the terminal value nor the integrand.
It is only the representative that is extended, never the equation. -/
theorem DaniellMildOn.restrict (hu : DaniellMildOn ξ g σ u) :
    DaniellMildThrough ξ g σ (Noise.upTo T.toNNReal u) := by
  refine ⟨hu.pred, fun t ht htT x => ?_⟩
  have he : integrand σ (Noise.upTo T.toNNReal u) t x = integrand σ u t x := by
    funext ⟨⟨s,y⟩,ω⟩
    by_cases hs : 0 < s ∧ s < t
    · simp only [integrand, upTo_eq u hs.1 (hs.2.le.trans htT) y ω]
    · simp only [integrand, ite_eq_right hs]
  rw [he]
  simp only [upTo_eq u ht htT]
  exact hu.equation t ht htT x

/-- UniquenessOn on (0,T] without even measurability of the original fields after T. -/
theorem uniqueness_daniell_on (hc : Chong d ξ.ν ξ.b p q) (hM : Comparison d ξ.ν p)
    (hσ : LipschitzWith L σ) (hu : DaniellMildOn ξ g σ u) (hv : DaniellMildOn ξ g σ v) :
    ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) := by
  intro t ht htT x
  simpa only [upTo_eq u ht htT, upTo_eq v ht htT] using
    uniqueness_daniell_finite hc hM hσ hu.restrict hv.restrict t ht htT x

/-- Stable noise with predictability required only on the observed interval. -/
theorem corollary_1_2_daniell_on {α : ℝ} {cPos cNeg : ℝ≥0}
    (hd : 0 < d) (hα : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ)))
    (hc : 0 < cPos + cNeg) (hν : ξ.ν = stableLevyMeasure α cPos cNeg)
    (hb : α < 1 → ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    (hσ : LipschitzWith L σ) (hu : DaniellMildOn ξ g σ u) (hv : DaniellMildOn ξ g σ v) :
    ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) := by
  intro t ht htT x
  simpa only [upTo_eq u ht htT, upTo_eq v ht htT] using
    corollary_1_2_daniell_finite hd hα hsub hc hν hb hσ hu.restrict hv.restrict t ht htT x

/-- Alternative names for the global data and solution types. -/
abbrev GlobalInitialData := InitialData
abbrev GlobalMild (ξ : Noise d P) := Mild ξ
abbrev GlobalDaniellMild (ξ : Noise d P) := DaniellMild ξ

end LevySHE
