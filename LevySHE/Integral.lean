module

public import LevySHE.Noise
public import LevyIntegration.Integral
public import LevySHE.Heat
public import LevySHE.Comparison
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open LevyIntegration

/-!
# The mild equation
The cutoff is applied to H z. Convergence is in probability.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace LevySHE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Signed initial data with finite heat convolutions. -/
structure InitialData (d : ℕ) where
  pos : Measure (Space d)
  neg : Measure (Space d)
  posLocal : IsLocallyFiniteMeasure pos
  negLocal : IsLocallyFiniteMeasure neg
  posInt : ∀ t : ℝ, 0 < t → ∀ x : Space d, Integrable (fun y => heat d t (x-y)) pos
  negInt : ∀ t : ℝ, 0 < t → ∀ x : Space d, Integrable (fun y => heat d t (x-y)) neg

def InitialData.evolve (g : InitialData d) (t : ℝ) (x : Space d) : ℝ :=
  (∫ y, heat d t (x-y) ∂g.pos) - ∫ y, heat d t (x-y) ∂g.neg

/-- The kernel vanishes off the open time interval (0,t). -/
def integrand (σ : ℝ → ℝ) (u : Field d Ω) (t : ℝ) (x : Space d) : Field d Ω :=
  fun z => if 0 < z.1.1 ∧ z.1.1 < t then
    heat d (t - z.1.1) (x - z.1.2) * σ (u z) else 0

/-- No growth or moment requirement is imposed on the field. -/
structure Mild (ξ : Noise d P) (g : InitialData d) (σ : ℝ → ℝ) (u : Field d Ω) : Prop where
  pred : ξ.Predictable u
  equation : ∀ (t : ℝ), 0 < t → ∀ x : Space d,
    ξ.IsIntegral (integrand σ u t x) (fun ω => u ((t,x),ω) - g.evolve t x)

/-- The assertion of Theorem 1.1 in the cutoff convention. This definition
states the target. It is separate from any proof of the target. -/
def Uniqueness (ξ : Noise d P) : Prop :=
  ∀ (p q : ℝ), Chong d ξ.ν ξ.b p q → Comparison d ξ.ν p →
  ∀ (g : InitialData d) (σ : ℝ → ℝ) (L : ℝ≥0), LipschitzWith L σ →
  ∀ u v : Field d Ω, Mild ξ g σ u → Mild ξ g σ v →
    ∀ t : ℝ, 0 < t → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω)

/-- Recover equality almost surely at each fixed space-time point. -/
theorem Mild.fixed_point {ξ : Noise d P} {g : InitialData d}
    {σ : ℝ → ℝ} {u v : Field d Ω} (hu : Mild ξ g σ u) (hv : Mild ξ g σ v)
    (he : u =ᵐ[(base d).prod P] v)
    (hn : ∀ᵐ ω ∂P, ∀ᵐ a ∂ξ.N ω, u (a.1,ω) = v (a.1,ω))
    {t : ℝ} (ht : 0 < t) (x : Space d) :
    ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) := by
  have h : integrand σ u t x =ᵐ[(base d).prod P] integrand σ v t x := by
    filter_upwards [he] with z hz
    simp only [integrand, hz]
  have h' : ∀ᵐ ω ∂P, ∀ᵐ a ∂ξ.N ω,
      integrand σ u t x (a.1,ω) = integrand σ v t x (a.1,ω) := by
    filter_upwards [hn] with ω hω
    filter_upwards [hω] with a ha
    simp only [integrand, ha]
  filter_upwards [(hu.equation t ht x).congr (hv.equation t ht x) h h'] with ω heq
  exact sub_left_inj.mp heq

/-- Signed initial data with finite heat convolutions up to and including T. -/
structure InitialDataOn (d : ℕ) (T : ℝ) where
  pos : Measure (Space d)
  neg : Measure (Space d)
  posLocal : IsLocallyFiniteMeasure pos
  negLocal : IsLocallyFiniteMeasure neg
  posInt : ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d, Integrable (fun y => heat d t (x-y)) pos
  negInt : ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d, Integrable (fun y => heat d t (x-y)) neg

variable {T : ℝ}

def InitialDataOn.evolve (g : InitialDataOn d T) (t : ℝ) (x : Space d) : ℝ :=
  (∫ y, heat d t (x-y) ∂g.pos) - ∫ y, heat d t (x-y) ∂g.neg

/-- No growth or moment requirement is imposed on the field. -/
structure MildOn (ξ : Noise d P) (g : InitialDataOn d T) (σ : ℝ → ℝ) (u : Field d Ω) : Prop where
  pred : ξ.Predictable u
  equation : ∀ (t : ℝ), 0 < t → t ≤ T → ∀ x : Space d,
    ξ.IsIntegral (integrand σ u t x) (fun ω => u ((t,x),ω) - g.evolve t x)

/-- The stronger local assertion on each prescribed interval (0,T]. -/
def UniquenessOn (ξ : Noise d P) : Prop :=
  ∀ (p q : ℝ), Chong d ξ.ν ξ.b p q → Comparison d ξ.ν p →
  ∀ {T : ℝ} (g : InitialDataOn d T) (σ : ℝ → ℝ) (L : ℝ≥0), LipschitzWith L σ →
  ∀ u v : Field d Ω, MildOn ξ g σ u → MildOn ξ g σ v →
    ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω)


/-- Restriction changes only the range of the heat-integrability hypotheses. -/
def InitialData.through (g : InitialData d) (T : ℝ) : InitialDataOn d T :=
  ⟨g.pos, g.neg, g.posLocal, g.negLocal, fun t ht _ => g.posInt t ht,
    fun t ht _ => g.negInt t ht⟩

/-- Every global mild solution solves the equation on each (0,T]. -/
theorem Mild.through {ξ : Noise d P} {g : InitialData d}
    {σ : ℝ → ℝ} {u : Field d Ω} (hu : Mild ξ g σ u) (T : ℝ) :
    MildOn ξ (g.through T) σ u :=
  ⟨hu.pred, fun t ht _ => hu.equation t ht⟩

/-- Fix the observation time first, then apply the finite theorem with T = t. -/
theorem UniquenessOn.global {ξ : Noise d P} (h : UniquenessOn ξ) : Uniqueness ξ := by
  intro p q hc hM g σ L hσ u v hu hv t ht x
  exact h p q hc hM (g.through t) σ L hσ u v (hu.through t) (hv.through t) t ht le_rfl x

end LevySHE
