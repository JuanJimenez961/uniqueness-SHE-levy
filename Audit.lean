import LevySHE
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
Use ordinary imports to examine private declarations as well as exported ones.
Select declarations by their defining module, including generated helpers.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut exported : Nat := 0
  let mut integration : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    let app := (`LevySHE).isPrefixOf owner
    if app || (`LevyIntegration).isPrefixOf owner then
      for ax in (← Lean.collectAxioms name) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} in {owner} depends on {ax}"
      if app then
        checked := checked + 1
        if (`LevySHE).isPrefixOf name then
          exported := exported + 1
      else
        integration := integration + 1
  if exported == 0 then throwError "no LevySHE declarations found"
  if integration == 0 then throwError "no LevyIntegration declarations imported"
  logInfo m!"Checked {checked} declarations in LevySHE, including {exported} under the public namespace."
  logInfo m!"Checked {integration} imported LevyIntegration declarations."

#check LevySHE.uniqueness_of_estimates
#print axioms LevySHE.uniqueness_of_estimates
#print axioms LevySHE.uniqueness_one
#print axioms LevySHE.uniqueness_one_sign
#print axioms LevySHE.MildOn.eq_at
#print axioms LevySHE.Mild.eq_constant
#print axioms LevySHE.MildOn.predictable_input
#print axioms LevySHE.Uniqueness.stable_density
#print axioms LevySHE.theorem_1_1_of_estimates
#print axioms LevySHE.corollary_1_2_of_estimates
#check LevySHE.theorem_1_1
#check LevySHE.corollary_1_2
#print axioms LevySHE.Noise.stopped_moment
#print axioms LevySHE.Noise.truncated_jump
#print axioms LevySHE.uniqueness
#print axioms LevySHE.theorem_1_1
#print axioms LevySHE.corollary_1_2
#print axioms LevySHE.uniqueness_on_line
#print axioms LevySHE.uniqueness_centered_one_sign
#print axioms LevySHE.uniqueness_tempered
#print axioms LevySHE.uniqueness_truncated_stable
#print axioms LevySHE.uniqueness_exponentially_tempered
#print axioms LevySHE.mild_iff_canonical
#print axioms LevySHE.mild_iff_daniell
#check LevySHE.uniqueness_canonical
#check LevySHE.uniqueness_daniell
#print axioms LevySHE.uniqueness_canonical
#print axioms LevySHE.uniqueness_daniell
#check LevySHE.uniqueness_daniell_on_line
#check LevySHE.corollary_1_2_daniell
#print axioms LevySHE.DaniellMild.finite_characteristics
#print axioms LevySHE.uniqueness_daniell_on_line
#print axioms LevySHE.corollary_1_2_daniell
#print axioms LevySHE.daniell_mild_iff_windows

open LevyIntegration MeasureTheory in
example {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ξ : LevyIntegration.Noise d P) {g : LevySHE.InitialData d}
    {σ : ℝ → ℝ} {L : NNReal} {u v : LevyIntegration.Field d Ω}
    {p q : ℝ} (hc : LevySHE.Chong d ξ.ν ξ.b p q) (hM : LevySHE.Comparison d ξ.ν p)
    (hσ : LipschitzWith L σ) (hu : LevySHE.Mild ξ g σ u) (hv : LevySHE.Mild ξ g σ v) :
    ∀ t : ℝ, 0 < t → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  LevySHE.theorem_1_1 hc hM hσ hu hv

/- Construct both global solutions directly from the library's Daniell extension.
No terminal time or separate characteristic bound is supplied. -/
open LevyIntegration MeasureTheory LevySHE in
example {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : LevyIntegration.Noise d P} {g : InitialData d}
    {σ : ℝ → ℝ} {L : NNReal} {u v : LevyIntegration.Field d Ω}
    {p q : ℝ} (hc : Chong d ξ.ν ξ.b p q) (hM : Comparison d ξ.ν p)
    (hσ : LipschitzWith L σ) (hp : ξ.Predictable u) (hq : ξ.Predictable v)
    (hu : ∀ t : ℝ, 0 < t → ∀ x : Space d,
      ξ.Extension (integrand σ u t x) (fun ω => u ((t,x),ω) - g.evolve t x))
    (hv : ∀ t : ℝ, 0 < t → ∀ x : Space d,
      ξ.Extension (integrand σ v t x) (fun ω => v ((t,x),ω) - g.evolve t x)) :
    ∀ t : ℝ, 0 < t → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  uniqueness_daniell (g := g) (u := u) (v := v) hc hM hσ ⟨hp,hu⟩ ⟨hq,hv⟩

#check LevySHE.theorem_1_1_finite
#check LevySHE.corollary_1_2_finite
#print axioms LevySHE.theorem_1_1_finite
#print axioms LevySHE.corollary_1_2_finite
#print axioms LevySHE.UniquenessOn.global
#check LevySHE.uniqueness_daniell_on
#print axioms LevySHE.uniqueness_daniell_on
#print axioms LevySHE.corollary_1_2_daniell_on
#print axioms LevySHE.HeatWindow.interior
#print axioms LevySHE.MildOn.stopped_equal
#print axioms LevySHE.ae_of_windows
#print axioms LevySHE.theorem_1_1_global
#print axioms LevySHE.corollary_1_2_global
#print axioms LevySHE.uniqueness_daniell_global
#print axioms LevySHE.corollary_1_2_daniell_global

/- Regression test. Construct the initial data from the two integrability
bounds on (0,T] and apply the Daniell theorem at the endpoint. No equation
or predictability of the input fields outside the interval is assumed. -/
open LevyIntegration MeasureTheory LevySHE in
example {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : LevyIntegration.Noise d P} {T : ℝ} (hT : 0 < T)
    (μ η : Measure (Space d)) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure η]
    (hμ : ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d, Integrable (fun y => heat d t (x-y)) μ)
    (hη : ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d, Integrable (fun y => heat d t (x-y)) η)
    {σ : ℝ → ℝ} {L : NNReal} {u v : LevyIntegration.Field d Ω}
    {p q : ℝ} (hc : Chong d ξ.ν ξ.b p q) (hM : Comparison d ξ.ν p)
    (hσ : LipschitzWith L σ)
    (hp : ξ.Predictable (LevyIntegration.Noise.upTo T.toNNReal u))
    (hq : ξ.Predictable (LevyIntegration.Noise.upTo T.toNNReal v))
    (hu : ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d,
      ξ.Extension (integrand σ u t x) (fun ω => u ((t,x),ω) -
        ((∫ y, heat d t (x-y) ∂μ) - ∫ y, heat d t (x-y) ∂η)))
    (hv : ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d,
      ξ.Extension (integrand σ v t x) (fun ω => v ((t,x),ω) -
        ((∫ y, heat d t (x-y) ∂μ) - ∫ y, heat d t (x-y) ∂η))) :
    ∀ x : Space d, ∀ᵐ ω ∂P, u ((T,x),ω) = v ((T,x),ω) := by
  let g : InitialDataOn d T := ⟨μ,η,inferInstance,inferInstance,hμ,hη⟩
  exact uniqueness_daniell_on (g := g) (u := u) (v := v) hc hM hσ ⟨hp,hu⟩ ⟨hq,hv⟩ T hT le_rfl
