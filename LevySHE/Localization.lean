module

public import LevySHE.AdaptedCounts
public import LevySHE.Weighted
public import LevyIntegration.Integrable
public import LevySHE.Predictable
public import LevySHE.Characteristic
public import LevySHE.Contraction

@[expose] public section

open LevyIntegration

/-!
# The two stochastic inequalities used in the reduction

All functions in the estimates are fixed by the noise, the two inputs
and the displayed parameters. Both estimates concern arbitrary predictable inputs and their
stochastic convolutions. Their statements do not involve the heat equation
or any particular Lipschitz coefficient.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace LevySHE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p q k a T : ℝ} {g : InitialDataOn d T}
  {σ : ℝ → ℝ} {L : ℝ≥0} {u v : Field d Ω}

/-- Terminal test at (T,0), independent of the shorter comparison window. -/
def test (T : ℝ) (σ : ℝ → ℝ) (u : Field d Ω) : Field d Ω :=
  integrand σ u T 0

def control (ξ : Noise d P) (T : ℝ) (σ : ℝ → ℝ) (u v : Field d Ω) :=
  ξ.characteristic ∘ (test T σ u - test T σ v)

def active (ξ : Noise d P) (T k : ℝ) (σ : ℝ → ℝ) (u v : Field d Ω) (n : ℕ) :=
  beforeLevel (control ξ T σ u v) n ∩ ξ.safe (test T σ u) (test T σ v) k n

theorem MildOn.measurable_control (hu : MildOn ξ g σ u) (hv : MildOn ξ g σ v)
    (hσ : Measurable σ) : Measurable (control ξ T σ u v) :=
  ξ.measurable_characteristic.comp
    ((measurable_integrand hσ hu.pred.measurable _ _).sub
      (measurable_integrand hσ hv.pred.measurable _ _))

theorem MildOn.measurable_active (hu : MildOn ξ g σ u) (hv : MildOn ξ g σ v)
    (hσ : Measurable σ) (k : ℝ) (n : ℕ) : MeasurableSet (active ξ T k σ u v n) :=
  (measurable_beforeLevel (hu.measurable_control hv hσ) n).inter
    (ξ.measurable_safe (hu.pred.integrand hσ _ _) (hv.pred.integrand hσ _ _) k n)

/-- The diagonal sequence m = M = n exhausts each window. -/
theorem MildOn.cover (hu : MildOn ξ g σ u) (hv : MildOn ξ g σ v) (hσ : Measurable σ)
    (hc : Chong d ξ.ν ξ.b p q) (hk : (d:ℝ)/q < k) (hT : 0 < T) (S : ℝ) :
    ∀ᵐ z ∂(window d S).prod P, ∀ᶠ n : ℕ in atTop, z ∈ active ξ T k σ u v n := by
  have hA : ∀ᵐ ω ∂P, (∫⁻ y, control ξ T σ u v (y,ω) ∂base d) ≠ ∞ :=
    hu.admissible_sub hv hσ hT le_rfl 0
  have hJ := ξ.cover_safe hc hk (hu.pred.integrand hσ _ _) (hv.pred.integrand hσ _ _)
    ((hu.pred.integrand hσ _ _).finite (hu.equation _ hT le_rfl 0).1)
    ((hv.pred.integrand hσ _ _).finite (hv.equation _ hT le_rfl 0).1) S
  filter_upwards [cover_beforeLevel hA S, hJ] with z hz hj
  exact hz.and hj

/-- Both stopping operations preserve the predictability of the coefficient
difference. The indicator at a jump only checks strictly earlier points. -/
theorem MildOn.predictable_input (hu : MildOn ξ g σ u) (hv : MildOn ξ g σ v)
    (hσ : Measurable σ) (hT : 0 < T) (k : ℝ) (n : ℕ) :
    ξ.Predictable ((active ξ T k σ u v n).indicator fun z => σ (u z) - σ (v z)) := by
  have hH := hu.pred.integrand hσ T 0
  have hG := hv.pred.integrand hσ T 0
  have hp := ξ.predictable_safe_indicator hH hG k n
    ((hu.pred.comp hσ).sub (hv.pred.comp hσ))
  have he := (hH.sub hG).beforeLevel hp (hu.admissible_sub hv hσ hT le_rfl 0) n
  unfold active
  rw [← Set.indicator_indicator]
  exact he

/-- General bound for the transformed marks in the stopped moment estimate. -/
def MarkBound (ξ : Noise d P) (a : ℝ) : Prop :=
  ∃ C B : ℝ≥0, ∀ h : ℝ, scaledMoment ξ.ν a h ≤ C + B * ξ.characteristic h

theorem Chong.mark_bound (hc : Chong d ξ.ν ξ.b p q) (hM : Comparison d ξ.ν p) :
    ∃ a : ℝ, p ≤ a ∧ a ≤ 2 ∧ a < 1 + 2 / (d : ℝ) ∧ MarkBound ξ a := by
  obtain ⟨a,ha,ha2,hs,B,hB⟩ := hc.exists_comparison hM
  refine ⟨a,ha,ha2,hs,(jumpMoment ξ.ν p 1).toNNReal,B,fun h => ?_⟩
  rw [ENNReal.coe_toNNReal hc.jumpMoment_finite]
  exact (scaledMoment_le hc.hp ha hB h).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl le_add_self))

/-- Two arbitrary predictable inputs and the difference of their stochastic
heat convolutions. Neither input is required to solve a stochastic equation. -/
structure ConvolutionPair (ξ : Noise d P) (W : HeatWindow) (f g Y : Field d Ω) : Prop where
  first : ξ.Predictable f
  second : ξ.Predictable g
  output : Measurable Y
  terminal₁ : ξ.admissible (test W.T id f)
  terminal₂ : ξ.admissible (test W.T id g)
  represented : ∀ᵐ x ∂window d W.S, ∃ I J : Ω → ℝ,
    ξ.IsIntegral (integrand id f x.1 x.2) I ∧
    ξ.IsIntegral (integrand id g x.1 x.2) J ∧
    ∀ᵐ ω ∂P, Y (x,ω) = I ω - J ω

/-- The common initial heat evolution cancels at every fixed output. -/
theorem MildOn.pair (W : HeatWindow) {g : InitialDataOn d W.T}
    (hu : MildOn ξ g σ u) (hv : MildOn ξ g σ v) (hσ : Measurable σ) :
    ConvolutionPair ξ W (σ ∘ u) (σ ∘ v) (u-v) := by
  have hT := W.hS.trans W.hST
  refine ⟨hu.pred.comp hσ, hv.pred.comp hσ, hu.pred.measurable.sub hv.pred.measurable,
    (hu.equation _ hT le_rfl 0).1, (hv.equation _ hT le_rfl 0).1, ?_⟩
  have hmem : ∀ᵐ x ∂window d W.S, x.1 ∈ Ioo 0 W.S := by
    rw [window_eq]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hmem] with x hx
  have hxt := (hx.2.trans W.hST).le
  refine ⟨_,_,hu.equation _ hx.1 hxt x.2,hv.equation _ hx.1 hxt x.2,
    ae_of_all _ fun ω => ?_⟩
  simp only [Pi.sub_apply, Prod.mk.eta, sub_sub_sub_cancel_right]

/-- First stochastic input. This variant of (2.10) uses positive time damping
and restricts the event further by the spatial cutoff. -/
def StoppedMomentLaw (ξ : Noise d P) : Prop :=
  ∀ {p q a k : ℝ} {W : HeatWindow}, Chong d ξ.ν ξ.b p q → p ≤ a → a ≤ 2 →
    a < 1 + 2 / (d : ℝ) → MarkBound ξ a → (d:ℝ)/q < k →
  ∀ {f g Y : Field d Ω}, ConvolutionPair ξ W f g Y →
  ∀ n : ℕ, 1 ≤ n → ∀ l : ℝ, 0 < l →
    TerminalEstimate P (control ξ W.T id f g) n W a l
      ((active ξ W.T k id f g n).indicator Y)

/-- Second stochastic input. The jump estimate after stopping and subtracting
the explicit drift when p ≥ 1. The input energy must first be shown finite. -/
def TruncatedJumpLaw (ξ : Noise d P) : Prop :=
  ∀ {p q k : ℝ} {W : HeatWindow}, Chong d ξ.ν ξ.b p q → (d:ℝ)/q < k →
    (d:ℝ)*(p-1)/2 + k*(p-q)/2 < 1 → (1 ≤ p → k*max (1-q) 0 < 2) →
  ∀ {f g Y : Field d Ω}, ConvolutionPair ξ W f g Y →
  ∀ n : ℕ, 1 ≤ n →
    let D := active ξ W.T k id f g n
    let U := D.indicator Y
    let F := D.indicator (f-g)
    ξ.Predictable F → ∃ B : ℝ≥0, ∀ l : ℝ, 0 < l →
      energy ((window d W.S).prod P) (weight d W l) p F ≠ ∞ →
      JumpEstimate P ξ.ν n W p k B l F (residual ξ.ν ξ.b n W.S p k D U F)

end LevySHE
