module

public import LevySHE.Main
public import LevyIntegration.DaniellCriterion
public import LevyIntegration.WindowMean

@[expose] public section

open LevyIntegration

/-! # Uniqueness with the Lévy–Itô and simple integral formulations -/
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevySHE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {R : MarkField d Ω} {H G : Field d Ω} {p : ℝ}


variable {g : InitialData d} {σ : ℝ → ℝ} {L : ℝ≥0} {u v : Field d Ω} {q : ℝ}

/-- A mild solution using the drift, the large jumps and the local L² integral. -/
structure CanonicalMild (ξ : Noise d P) (g : InitialData d) (σ : ℝ → ℝ)
    (u : Field d Ω) : Prop where
  pred : ξ.Predictable u
  equation : ∀ (t : ℝ), 0 < t → ∀ x : Space d,
    ξ.Canonical (integrand σ u t x) (fun ω => u ((t,x),ω) - g.evolve t x)

/-- Equation (1.4) using the Daniell mean and finite sums of basis values. -/
structure DaniellMild (ξ : Noise d P) (g : InitialData d) (σ : ℝ → ℝ)
    (u : Field d Ω) : Prop where
  pred : ξ.Predictable u
  equation : ∀ (t : ℝ), 0 < t → ∀ x : Space d,
    ξ.Extension (integrand σ u t x) (fun ω => u ((t,x),ω) - g.evolve t x)

/-- Finiteness of the two characteristic integrals at each observation point. -/
def FiniteCharacteristics (ξ : Noise d P) (σ : ℝ → ℝ) (u : Field d Ω) : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ x : Space d, ξ.admissible (integrand σ u t x)

theorem mild_iff_canonical (hσ : Measurable σ) :
    Mild ξ g σ u ↔ CanonicalMild ξ g σ u := by
  constructor
  · intro h
    exact ⟨h.pred, fun t ht x => (Noise.integral_iff_canonical
      (h.pred.integrand hσ t x)).mp (h.equation t ht x)⟩
  · intro h
    exact ⟨h.pred, fun t ht x => (Noise.integral_iff_canonical
      (h.pred.integrand hσ t x)).mpr (h.equation t ht x)⟩

theorem mild_iff_daniell_with_characteristics (hσ : Measurable σ) :
    Mild ξ g σ u ↔ DaniellMild ξ g σ u ∧ FiniteCharacteristics ξ σ u := by
  constructor
  · intro h
    have ha : FiniteCharacteristics ξ σ u := fun t ht x => (h.equation t ht x).1
    exact ⟨⟨h.pred, fun t ht x => (Noise.integral_iff_extension
      (h.pred.integrand hσ t x) (ha t ht x)).mp (h.equation t ht x)⟩,ha⟩
  · rintro ⟨h,ha⟩
    exact ⟨h.pred, fun t ht x => (Noise.integral_iff_extension
      (h.pred.integrand hσ t x) (ha t ht x)).mpr (h.equation t ht x)⟩

/-- Theorem 1.1 with the Lévy–Itô integral. -/
theorem uniqueness_canonical (hc : Chong d ξ.ν ξ.b p q) (hM : Comparison d ξ.ν p)
    (hσ : LipschitzWith L σ) (hu : CanonicalMild ξ g σ u) (hv : CanonicalMild ξ g σ v) :
    ∀ t : ℝ, 0 < t → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  theorem_1_1 hc hM hσ ((mild_iff_canonical hσ.continuous.measurable).mpr hu)
    ((mild_iff_canonical hσ.continuous.measurable).mpr hv)

/-- The two characteristic integrals are finite at every fixed output. -/
theorem DaniellMild.finite_characteristics (hu : DaniellMild ξ g σ u)
    (hσ : Measurable σ) : FiniteCharacteristics ξ σ u :=
  fun t ht x => (hu.equation t ht x).admissible (hu.pred.integrand hσ t x)

theorem mild_iff_daniell (hσ : Measurable σ) :
    Mild ξ g σ u ↔ DaniellMild ξ g σ u := by
  rw [mild_iff_daniell_with_characteristics hσ]
  exact ⟨And.left, fun h => ⟨h, h.finite_characteristics hσ⟩⟩

theorem DaniellMild.mild (hu : DaniellMild ξ g σ u) (hσ : Measurable σ) :
    Mild ξ g σ u := (mild_iff_daniell hσ).mpr hu

/-- Theorem 1.1 with the Daniell extension. The hypotheses impose
no separate integrability condition on either solution. -/
theorem uniqueness_daniell (hc : Chong d ξ.ν ξ.b p q) (hM : Comparison d ξ.ν p)
    (hσ : LipschitzWith L σ) (hu : DaniellMild ξ g σ u) (hv : DaniellMild ξ g σ v) :
    ∀ t : ℝ, 0 < t → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  theorem_1_1 hc hM hσ (hu.mild hσ.continuous.measurable) (hv.mild hσ.continuous.measurable)

/-- On the line condition (M) drops out. -/
theorem uniqueness_daniell_on_line {ξ : Noise 1 P} (hc : Chong 1 ξ.ν ξ.b p q)
    {g : InitialData 1} {u v : Field 1 Ω} (hσ : LipschitzWith L σ)
    (hu : DaniellMild ξ g σ u) (hv : DaniellMild ξ g σ v) :
    ∀ t : ℝ, 0 < t → ∀ x : Space 1, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  uniqueness_daniell hc (comparison_one ξ.ν p) hσ hu hv

/-- Corollary 1.2 for the integral constructed from simple functions. -/
theorem corollary_1_2_daniell
    {α : ℝ} {cPos cNeg : ℝ≥0}
    (hd : 0 < d) (hα : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ)))
    (hc : 0 < cPos + cNeg) (hν : ξ.ν = stableLevyMeasure α cPos cNeg)
    (hb : α < 1 → ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    (hσ : LipschitzWith L σ) (hu : DaniellMild ξ g σ u) (hv : DaniellMild ξ g σ v) :
    ∀ t : ℝ, 0 < t → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  corollary_1_2 hd hα hsub hc hν hb hσ
    (hu.mild hσ.continuous.measurable) (hv.mild hσ.continuous.measurable)


/-- Restricting all simple tests to a fixed increasing exhaustion gives
the same class of solutions. -/
theorem daniell_mild_iff_windows {W : ℕ → Set (ST d)}
    (hW : WindowExhaustion W) (hσ : Measurable σ) :
    DaniellMild ξ g σ u ↔ ξ.Predictable u ∧
      ∀ (t : ℝ), 0 < t → ∀ x : Space d,
        ξ.WindowExtension W (integrand σ u t x) (fun ω => u ((t,x),ω) - g.evolve t x) := by
  constructor
  · intro h
    exact ⟨h.pred, fun t ht x => (Noise.window_extension_iff hW
      (h.pred.integrand hσ t x)).mpr (h.equation t ht x)⟩
  · rintro ⟨hp,hu⟩
    exact ⟨hp, fun t ht x => (Noise.window_extension_iff hW
      (hp.integrand hσ t x)).mp (hu t ht x)⟩

alias uniqueness_daniell_global := uniqueness_daniell
alias corollary_1_2_daniell_global := corollary_1_2_daniell

section FiniteInterval

variable {T : ℝ} {g : InitialDataOn d T} {σ : ℝ → ℝ} {L : ℝ≥0} {u v : Field d Ω} {q : ℝ}

/-- A mild solution using the drift, the large jumps and the local L² integral. -/
structure CanonicalMildOn (ξ : Noise d P) (g : InitialDataOn d T) (σ : ℝ → ℝ)
    (u : Field d Ω) : Prop where
  pred : ξ.Predictable u
  equation : ∀ (t : ℝ), 0 < t → t ≤ T → ∀ x : Space d,
    ξ.Canonical (integrand σ u t x) (fun ω => u ((t,x),ω) - g.evolve t x)

/-- A mild solution using the Daniell mean and finite sums of basis values. -/
structure DaniellMildThrough (ξ : Noise d P) (g : InitialDataOn d T) (σ : ℝ → ℝ)
    (u : Field d Ω) : Prop where
  pred : ξ.Predictable u
  equation : ∀ (t : ℝ), 0 < t → t ≤ T → ∀ x : Space d,
    ξ.Extension (integrand σ u t x) (fun ω => u ((t,x),ω) - g.evolve t x)

/-- Finiteness of the two characteristic integrals at each observation point up to T. -/
def FiniteCharacteristicsOn (ξ : Noise d P) (T : ℝ) (σ : ℝ → ℝ) (u : Field d Ω) : Prop :=
  ∀ (t : ℝ), 0 < t → t ≤ T → ∀ x : Space d, ξ.admissible (integrand σ u t x)

theorem mild_iff_canonical_finite (hσ : Measurable σ) :
    MildOn ξ g σ u ↔ CanonicalMildOn ξ g σ u := by
  constructor
  · intro h
    exact ⟨h.pred, fun t ht htT x => (Noise.integral_iff_canonical
      (h.pred.integrand hσ t x)).mp (h.equation t ht htT x)⟩
  · intro h
    exact ⟨h.pred, fun t ht htT x => (Noise.integral_iff_canonical
      (h.pred.integrand hσ t x)).mpr (h.equation t ht htT x)⟩

theorem mild_iff_daniell_with_characteristics_finite (hσ : Measurable σ) :
    MildOn ξ g σ u ↔ DaniellMildThrough ξ g σ u ∧ FiniteCharacteristicsOn ξ T σ u := by
  constructor
  · intro h
    have ha : FiniteCharacteristicsOn ξ T σ u := fun t ht htT x => (h.equation t ht htT x).1
    exact ⟨⟨h.pred, fun t ht htT x => (Noise.integral_iff_extension
      (h.pred.integrand hσ t x) (ha t ht htT x)).mp (h.equation t ht htT x)⟩,ha⟩
  · rintro ⟨h,ha⟩
    exact ⟨h.pred, fun t ht htT x => (Noise.integral_iff_extension
      (h.pred.integrand hσ t x) (ha t ht htT x)).mpr (h.equation t ht htT x)⟩

/-- Finite-interval version of Theorem 1.1 with the Lévy–Itô integral. -/
theorem uniqueness_canonical_finite (hc : Chong d ξ.ν ξ.b p q) (hM : Comparison d ξ.ν p)
    (hσ : LipschitzWith L σ) (hu : CanonicalMildOn ξ g σ u) (hv : CanonicalMildOn ξ g σ v) :
    ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  theorem_1_1_finite hc hM hσ ((mild_iff_canonical_finite hσ.continuous.measurable).mpr hu)
    ((mild_iff_canonical_finite hσ.continuous.measurable).mpr hv)

/-- The two characteristic integrals are finite at every fixed output up to T. -/
theorem DaniellMildThrough.finite_characteristics (hu : DaniellMildThrough ξ g σ u)
    (hσ : Measurable σ) : FiniteCharacteristicsOn ξ T σ u :=
  fun t ht htT x => (hu.equation t ht htT x).admissible (hu.pred.integrand hσ t x)

theorem mild_iff_daniell_finite (hσ : Measurable σ) :
    MildOn ξ g σ u ↔ DaniellMildThrough ξ g σ u := by
  rw [mild_iff_daniell_with_characteristics_finite hσ]
  exact ⟨And.left, fun h => ⟨h, h.finite_characteristics hσ⟩⟩

theorem DaniellMildThrough.mild (hu : DaniellMildThrough ξ g σ u) (hσ : Measurable σ) :
    MildOn ξ g σ u := (mild_iff_daniell_finite hσ).mpr hu

/-- Finite-interval version of Theorem 1.1 with the Daniell extension. The hypotheses impose
no separate integrability condition on either solution. -/
theorem uniqueness_daniell_finite (hc : Chong d ξ.ν ξ.b p q) (hM : Comparison d ξ.ν p)
    (hσ : LipschitzWith L σ) (hu : DaniellMildThrough ξ g σ u) (hv : DaniellMildThrough ξ g σ v) :
    ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  theorem_1_1_finite hc hM hσ (hu.mild hσ.continuous.measurable) (hv.mild hσ.continuous.measurable)

/-- On the line condition (M) drops out. -/
theorem uniqueness_daniell_on_line_finite {ξ : Noise 1 P} (hc : Chong 1 ξ.ν ξ.b p q)
    {g : InitialDataOn 1 T} {u v : Field 1 Ω} (hσ : LipschitzWith L σ)
    (hu : DaniellMildThrough ξ g σ u) (hv : DaniellMildThrough ξ g σ v) :
    ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space 1, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  uniqueness_daniell_finite hc (comparison_one ξ.ν p) hσ hu hv

/-- Finite-interval version of Corollary 1.2 for the integral constructed from simple functions. -/
theorem corollary_1_2_daniell_finite
    {α : ℝ} {cPos cNeg : ℝ≥0}
    (hd : 0 < d) (hα : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ)))
    (hc : 0 < cPos + cNeg) (hν : ξ.ν = stableLevyMeasure α cPos cNeg)
    (hb : α < 1 → ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    (hσ : LipschitzWith L σ) (hu : DaniellMildThrough ξ g σ u) (hv : DaniellMildThrough ξ g σ v) :
    ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  corollary_1_2_finite hd hα hsub hc hν hb hσ
    (hu.mild hσ.continuous.measurable) (hv.mild hσ.continuous.measurable)


/-- Restricting all simple tests to a fixed increasing exhaustion gives
the same class of solutions. -/
theorem daniell_mild_iff_windows_finite {W : ℕ → Set (ST d)}
    (hW : WindowExhaustion W) (hσ : Measurable σ) :
    DaniellMildThrough ξ g σ u ↔ ξ.Predictable u ∧
      ∀ (t : ℝ), 0 < t → t ≤ T → ∀ x : Space d,
        ξ.WindowExtension W (integrand σ u t x) (fun ω => u ((t,x),ω) - g.evolve t x) := by
  constructor
  · intro h
    exact ⟨h.pred, fun t ht htT x => (Noise.window_extension_iff hW
      (h.pred.integrand hσ t x)).mpr (h.equation t ht htT x)⟩
  · rintro ⟨hp,hu⟩
    exact ⟨hp, fun t ht htT x => (Noise.window_extension_iff hW
      (hp.integrand hσ t x)).mp (hu t ht htT x)⟩

end FiniteInterval

theorem DaniellMild.through (hu : DaniellMild ξ g σ u) (T : ℝ) :
    DaniellMildThrough ξ (g.through T) σ u :=
  ⟨hu.pred, fun t ht _ => hu.equation t ht⟩

end LevySHE
