module

public import LevyIntegration.Admissible
public import LevySHE.Integral

@[expose] public section

open LevyIntegration

open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace LevySHE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem measurable_integrand {σ : ℝ → ℝ} {u : Field d Ω}
    (hσ : Measurable σ) (hu : Measurable u) (t : ℝ) (x : Space d) :
    Measurable (integrand σ u t x) := by
  have hs : Measurable fun z : ST d × Ω => z.1.1 := measurable_fst.fst
  have hx : Measurable fun z : ST d × Ω => z.1.2 := measurable_fst.snd
  unfold integrand
  refine Measurable.ite ((measurableSet_lt (measurable_const (a := (0 : ℝ))) hs).inter
    (measurableSet_lt hs (measurable_const (a := t)))) (Measurable.mul ?_ (hσ.comp hu)) measurable_const
  unfold heat
  fun_prop

/-- At (T,0), admissibility of the difference gives the terminal bound (2.3). -/
theorem MildOn.admissible_sub {ξ : Noise d P} {T : ℝ} {g : InitialDataOn d T}
    {σ : ℝ → ℝ} {u v : Field d Ω} (hu : MildOn ξ g σ u) (hv : MildOn ξ g σ v)
    (hσ : Measurable σ) {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : Space d) :
    ξ.admissible (integrand σ u t x - integrand σ v t x) :=
  Noise.admissible_sub (measurable_integrand hσ hu.pred.measurable t x)
    (measurable_integrand hσ hv.pred.measurable t x) (hu.equation t ht htT x).1 (hv.equation t ht htT x).1

end LevySHE
