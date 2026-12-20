module

public import LevyIntegration.BasicTheory
public import LevySHE.Reduction
public import LevySHE.StableDensity
public import LevySHE.TerminalLaw
public import LevySHE.SpatialLaw

@[expose] public section

open LevyIntegration

/-!
# Statements corresponding to Theorem 1.1 and Corollary 1.2

Both localized estimates are proved for arbitrary predictable inputs.
The manuscript statements quantify over every positive time. The finite-interval
theorems below also allow solutions given only through a prescribed horizon.
-/

open MeasureTheory
open scoped ENNReal NNReal
namespace LevySHE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {g : InitialData d} {σ : ℝ → ℝ} {L : ℝ≥0}
    {u v : Field d Ω}

theorem Noise.stopped_moment (ξ : Noise d P) : StoppedMomentLaw ξ :=
  stoppedMomentLaw_of_scalar ξ ξ.linear ξ.local_moment

theorem Noise.truncated_jump (ξ : Noise d P) : TruncatedJumpLaw ξ :=
  truncatedJumpLaw_of_scalar ξ ξ.linear ξ.local_moment

/-- Global uniqueness with the characteristic truncation integral. -/
theorem uniqueness (ξ : Noise d P) : Uniqueness ξ :=
  uniqueness_of_estimates ξ.stopped_moment ξ.truncated_jump

/-- Reduction of the general theorem to the two convolution estimates.
The time and space quantifiers stand outside the almost sure statement. -/
theorem theorem_1_1_of_estimates
    (hm : StoppedMomentLaw ξ) (hj : TruncatedJumpLaw ξ)
    {p q : ℝ} (hc : Chong d ξ.ν ξ.b p q) (hM : Comparison d ξ.ν p)
    (hσ : LipschitzWith L σ) (hu : Mild ξ g σ u) (hv : Mild ξ g σ v) :
    ∀ t : ℝ, 0 < t → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  uniqueness_of_estimates hm hj p q hc hM g σ L hσ u v hu hv

/-- Reduction for stable noise. -/
theorem corollary_1_2_of_estimates
    (hm : StoppedMomentLaw ξ) (hj : TruncatedJumpLaw ξ)
    {α : ℝ} {cPos cNeg : ℝ≥0}
    (hd : 0 < d) (hα : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ)))
    (hc : 0 < cPos + cNeg) (hν : ξ.ν = stableLevyMeasure α cPos cNeg)
    (hb : α < 1 → ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    (hσ : LipschitzWith L σ) (hu : Mild ξ g σ u) (hv : Mild ξ g σ v) :
    ∀ t : ℝ, 0 < t → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) := by
  intro t ht x
  exact (uniqueness_of_estimates hm hj).stable_density hd hα hsub hc hν hb hσ hu hv ht x


/-- Theorem 1.1. Global uniqueness for general pure-jump Lévy noise with deterministic drift.
The time and space quantifiers stand outside the almost sure statement. -/
theorem theorem_1_1
    {p q : ℝ} (hc : Chong d ξ.ν ξ.b p q) (hM : Comparison d ξ.ν p)
    (hσ : LipschitzWith L σ) (hu : Mild ξ g σ u) (hv : Mild ξ g σ v) :
    ∀ t : ℝ, 0 < t → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  uniqueness ξ p q hc hM g σ L hσ u v hu hv

/-- Corollary 1.2. Global uniqueness for stable noise with either or both signs. -/
theorem corollary_1_2
    {α : ℝ} {cPos cNeg : ℝ≥0}
    (hd : 0 < d) (hα : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ)))
    (hc : 0 < cPos + cNeg) (hν : ξ.ν = stableLevyMeasure α cPos cNeg)
    (hb : α < 1 → ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    (hσ : LipschitzWith L σ) (hu : Mild ξ g σ u) (hv : Mild ξ g σ v) :
    ∀ t : ℝ, 0 < t → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) := by
  intro t ht x
  exact (uniqueness ξ).stable_density hd hα hsub hc hν hb hσ hu hv ht x


/-- Chong's condition alone suffices on the line. -/
theorem uniqueness_on_line {ξ : Noise 1 P} {p q : ℝ} (hc : Chong 1 ξ.ν ξ.b p q)
    {g : InitialData 1} {u v : Field 1 Ω}
    (hσ : LipschitzWith L σ) (hu : Mild ξ g σ u) (hv : Mild ξ g σ v) :
    ∀ t : ℝ, 0 < t → ∀ x : Space 1, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  theorem_1_1 hc (comparison_one ξ.ν p) hσ hu hv

/-- Under the one-sided conditions (1.5), no moment comparison is needed. -/
theorem uniqueness_centered_one_sign {p q : ℝ}
    (hc : Chong d ξ.ν ξ.b p q) (hp : p ≤ 1)
    (hcenter : ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    (hsign : (∀ᵐ z ∂ξ.ν, 0 ≤ z) ∨ (∀ᵐ z ∂ξ.ν, z ≤ 0))
    (hσ : LipschitzWith L σ) (hu : Mild ξ g σ u) (hv : Mild ξ g σ v) :
    ∀ t : ℝ, 0 < t → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  fun t ht => uniqueness_one_sign ξ.stopped_moment ξ.truncated_jump hc hp hcenter hsign hσ
    (hu.through t) (hv.through t) t ht le_rfl

section FiniteInterval

variable {T : ℝ} {g : InitialDataOn d T}

/-- Uniqueness on any prescribed interval (0,T]. -/
theorem uniqueness_finite (ξ : Noise d P) : UniquenessOn ξ :=
  uniqueness_finite_of_estimates ξ.stopped_moment ξ.truncated_jump

/-- General pure-jump Lévy noise with deterministic drift on (0, T].
The time and space quantifiers stand outside the almost sure statement. -/
theorem theorem_1_1_finite
    {p q : ℝ} (hc : Chong d ξ.ν ξ.b p q) (hM : Comparison d ξ.ν p)
    (hσ : LipschitzWith L σ) (hu : MildOn ξ g σ u) (hv : MildOn ξ g σ v) :
    ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  uniqueness_finite ξ p q hc hM g σ L hσ u v hu hv

/-- The stable density may have unequal weights on the two half-lines. -/
theorem corollary_1_2_finite
    {α : ℝ} {cPos cNeg : ℝ≥0}
    (hd : 0 < d) (hα : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ)))
    (hc : 0 < cPos + cNeg) (hν : ξ.ν = stableLevyMeasure α cPos cNeg)
    (hb : α < 1 → ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    (hσ : LipschitzWith L σ) (hu : MildOn ξ g σ u) (hv : MildOn ξ g σ v) :
    ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) := by
  intro t ht htT x
  exact (uniqueness_finite ξ).stable_density hd hα hsub hc hν hb hσ hu hv ht htT x


/-- Chong's condition alone suffices on the line. -/
theorem uniqueness_on_line_finite {ξ : Noise 1 P} {p q : ℝ} (hc : Chong 1 ξ.ν ξ.b p q)
    {g : InitialDataOn 1 T} {u v : Field 1 Ω}
    (hσ : LipschitzWith L σ) (hu : MildOn ξ g σ u) (hv : MildOn ξ g σ v) :
    ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space 1, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  theorem_1_1_finite hc (comparison_one ξ.ν p) hσ hu hv

/-- For centered one-sided jumps with p ≤ 1, no moment comparison is needed. -/
theorem uniqueness_centered_one_sign_finite {p q : ℝ}
    (hc : Chong d ξ.ν ξ.b p q) (hp : p ≤ 1)
    (hcenter : ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    (hsign : (∀ᵐ z ∂ξ.ν, 0 ≤ z) ∨ (∀ᵐ z ∂ξ.ν, z ≤ 0))
    (hσ : LipschitzWith L σ) (hu : MildOn ξ g σ u) (hv : MildOn ξ g σ v) :
    ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  uniqueness_one_sign ξ.stopped_moment ξ.truncated_jump hc hp hcenter hsign hσ hu hv

end FiniteInterval

alias theorem_1_1_global := theorem_1_1
alias corollary_1_2_global := corollary_1_2

end LevySHE
