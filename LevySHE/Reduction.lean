module

public import LevySHE.Localization
public import LevyIntegration.Algebra.Linear

@[expose] public section

open LevyIntegration

/-!
# From the two pointwise estimates to uniqueness

This reduction takes the two convolution estimates as inputs. Main.lean
supplies their proofs and applies the reduction to the general equation.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace LevySHE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p q k a S T : ℝ} {g : InitialDataOn d T}
  {σ : ℝ → ℝ} {L : ℝ≥0} {u v : Field d Ω}

/-- Equality on each member of the countable localization. -/
theorem MildOn.stopped_equal (hu : MildOn ξ g σ u) (hv : MildOn ξ g σ v)
    (hm : StoppedMomentLaw ξ) (hj : TruncatedJumpLaw ξ)
    (hc : Chong d ξ.ν ξ.b p q) (hpa : p ≤ a) (ha2 : a ≤ 2)
    (has : a < 1 + 2 / (d:ℝ)) (hmark : MarkBound ξ a)
    (hk : (d:ℝ)/q < k) (hz : (d:ℝ)*(p-1)/2 + k*(p-q)/2 < 1)
    (he : 1 ≤ p → k*max (1-q) 0 < 2) (hS : 0 < S) (hST : S < T)
    (hL : LipschitzWith L σ) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ z ∂(window d S).prod P, z ∈ active ξ T k σ u v n → u z = v z := by
  let _ := ξ.isProbability
  let _ := ξ.sigmaFinite
  let W := HeatWindow.interior hS hST
  let D := active ξ T k σ u v n
  let U := D.indicator (u-v)
  let F := D.indicator fun z => σ (u z) - σ (v z)
  have hσ := hL.continuous.measurable
  have hD := hu.measurable_active hv hσ k n
  have hU : Measurable U := (hu.pred.measurable.sub hv.pred.measurable).indicator hD
  have hF : Measurable F :=
    ((hσ.comp hu.pred.measurable).sub (hσ.comp hv.pred.measurable)).indicator hD
  have hpair := MildOn.pair W hu hv hσ
  obtain ⟨l,hl,ε,hsmall,hop⟩ := contraction (W := W) hc hn hk hz he hD hU hF
    (hj (W := W) hc hk hz he hpair n hn (hu.predictable_input hv hσ (hS.trans hST) k n)) L
  have hterm := hm (W := W) hc hpa ha2 has hmark hk hpair n hn l hl
  have hfin := hterm.finite hc.hd hc.hp hpa has hl.le (hu.measurable_control hv hσ) hU
  have hcomp := energy_lipschitz ((window d S).prod P) (weight d W l) hc.hp D u v hL
  have hf := ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hc.hp.le ENNReal.coe_ne_top) hfin) hcomp
  have hbound := (hop hf).trans (mul_le_mul' le_rfl hcomp)
  rw [← mul_assoc] at hbound
  have hzero := ae_zero_of_energy_contraction hc.hp (measurable_weight d W l).aemeasurable
    (weight_ne_zero d P W l) hU.aemeasurable hfin hsmall hbound
  filter_upwards [hzero] with z hz'
  intro hd
  exact sub_eq_zero.mp (by simpa only [U, D, Set.indicator_of_mem hd, Pi.sub_apply] using hz')

/-- Exhaust the open interval with rational upper endpoints. The resulting
exceptional set is independent of the observation time. -/
theorem ae_of_windows [IsProbabilityMeasure P]
    (h : ∀ S : ℝ, 0 < S → S < T → u =ᵐ[(window d S).prod P] v) :
    ∀ᵐ z ∂(base d).prod P, 0 < z.1.1 → z.1.1 < T → u z = v z := by
  have hq : ∀ q : ℚ, ∀ᵐ z ∂(base d).prod P, 0 < (q:ℝ) → (q:ℝ) < T →
      z.1.1 < (q:ℝ) → u z = v z := by
    intro q
    by_cases hq : 0 < (q:ℝ) ∧ (q:ℝ) < T
    · let E := {y : ST d | y.1 < (q:ℝ)}
      have he : MeasurableSet E := measurableSet_lt measurable_fst measurable_const
      have hw : (window d (q:ℝ)).prod P = ((base d).prod P).restrict (E ×ˢ univ) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
        rfl
      have hh := h (q:ℝ) hq.1 hq.2
      rw [hw, Filter.EventuallyEq, ae_restrict_iff' (he.prod MeasurableSet.univ)] at hh
      filter_upwards [hh] with z hz using fun _ _ hs => hz ⟨hs,mem_univ _⟩
    · exact ae_of_all _ fun _ hp ht => (hq ⟨hp,ht⟩).elim
  filter_upwards [ae_all_iff.mpr hq] with z hz
  intro hp ht
  obtain ⟨q,hlo,hhi⟩ := exists_rat_btwn ht
  exact hz q (hp.trans hlo) hhi hlo

/-- At t = T as well, the integrands use only the open interval (0,T).
Transfer equality of the predictable integrands to their integrals. -/
theorem MildOn.eq_at (hu : MildOn ξ g σ u) (hv : MildOn ξ g σ v)
    (hσ : Measurable σ)
    (he : ∀ᵐ z ∂(base d).prod P, 0 < z.1.1 → z.1.1 < T → u z = v z)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : Space d) :
    ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) := by
  have hi : integrand σ u t x =ᵐ[(base d).prod P] integrand σ v t x := by
    filter_upwards [he] with z hz
    by_cases h : 0 < z.1.1 ∧ z.1.1 < t
    · simp only [integrand, hz h.1 (h.2.trans_le htT)]
    · simp only [integrand, ite_eq_right h]
  have h := (hu.equation t ht htT x).congr_ae (hv.equation t ht htT x)
    (hu.pred.integrand hσ t x) (hv.pred.integrand hσ t x) hi
  filter_upwards [h] with ω hω using sub_left_inj.mp hω

theorem MildOn.eq_of_estimates (hu : MildOn ξ g σ u) (hv : MildOn ξ g σ v)
    (hm : StoppedMomentLaw ξ) (hj : TruncatedJumpLaw ξ)
    (hc : Chong d ξ.ν ξ.b p q) (hpa : p ≤ a) (ha2 : a ≤ 2)
    (has : a < 1 + 2 / (d:ℝ)) (hmark : MarkBound ξ a)
    (hL : LipschitzWith L σ) (t : ℝ) (ht : 0 < t) (htT : t ≤ T) (x : Space d) :
    ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) := by
  let _ := ξ.isProbability
  obtain ⟨k,hk,hz,he⟩ := exists_cutoff_exponent (by exact_mod_cast hc.hd)
    hc.hp hc.hsub hc.hchong hc.hqp
  refine hu.eq_at hv hL.continuous.measurable (ae_of_windows ?_) ht htT x
  intro S hS hST
  have hloc : ∀ n : ℕ, ∀ᵐ z ∂(window d S).prod P,
      1 ≤ n → z ∈ active ξ T k σ u v n → u z = v z := by
    intro n
    by_cases hn : 1 ≤ n
    · exact (hu.stopped_equal hv hm hj hc hpa ha2 has hmark hk hz he hS hST hL hn).mono
        fun _ h _ => h
    · exact ae_of_all _ fun _ hn' => (hn hn').elim
  filter_upwards [hu.cover hv hL.continuous.measurable hc hk (hS.trans hST) S,
    ae_all_iff.mpr hloc] with z hcover h
  obtain ⟨n,hn,hd⟩ := ((eventually_ge_atTop 1).and hcover).exists
  exact h n hn hd

/-- Conditional uniqueness on a finite interval. -/
theorem uniqueness_finite_of_estimates (hm : StoppedMomentLaw ξ) (hj : TruncatedJumpLaw ξ) :
    UniquenessOn ξ := by
  intro p q hc hM T g σ L hL u v hu hv
  obtain ⟨a,hpa,ha2,has,hmark⟩ := hc.mark_bound hM
  exact hu.eq_of_estimates hv hm hj hc hpa ha2 has hmark hL

/-- The one-dimensional specialization does not assume (M). -/
theorem uniqueness_one {ξ : Noise 1 P} (hm : StoppedMomentLaw ξ) (hj : TruncatedJumpLaw ξ)
    (hc : Chong 1 ξ.ν ξ.b p q) {g : InitialDataOn 1 T} {u v : Field 1 Ω}
    (hL : LipschitzWith L σ) (hu : MildOn ξ g σ u) (hv : MildOn ξ g σ v) :
    ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space 1, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  uniqueness_finite_of_estimates hm hj p q hc (comparison_one ξ.ν p) g σ L hL u v hu hv

/-- With jumps of one sign and the centered drift, choose a = 1. -/
theorem uniqueness_one_sign (hm : StoppedMomentLaw ξ) (hj : TruncatedJumpLaw ξ)
    (hc : Chong d ξ.ν ξ.b p q) (hp : p ≤ 1)
    (hcenter : ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    (hsign : (∀ᵐ z ∂ξ.ν, 0 ≤ z) ∨ (∀ᵐ z ∂ξ.ν, z ≤ 0))
    (hL : LipschitzWith L σ) (hu : MildOn ξ g σ u) (hv : MildOn ξ g σ v) :
    ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast hc.hd
  have hmark : MarkBound ξ 1 := by
    refine ⟨0,1, fun h => ?_⟩
    simpa only [ENNReal.coe_zero, ENNReal.coe_one, zero_add, one_mul] using
      ξ.scaled_one_le_characteristic hc hp hcenter hsign h
  exact hu.eq_of_estimates hv hm hj hc hp (by norm_num)
    (lt_add_of_pos_right _ (by positivity)) hmark hL

/-- An unconditional check on the integral definition for constant coefficients. -/
theorem MildOn.eq_constant {c : ℝ} (hu : MildOn ξ g (fun _ => c) u) (hv : MildOn ξ g (fun _ => c) v)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : Space d) :
    ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) := by
  have hi := hu.equation t ht htT x
  have hj := hv.equation t ht htT x
  have he := hi.congr hj (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)
  filter_upwards [he] with ω hω using sub_left_inj.mp hω

/-- The global version of the reduction. -/
theorem uniqueness_of_estimates (hm : StoppedMomentLaw ξ) (hj : TruncatedJumpLaw ξ) :
    Uniqueness ξ :=
  (uniqueness_finite_of_estimates hm hj).global

theorem Mild.eq_constant {g : InitialData d} {c : ℝ}
    (hu : Mild ξ g (fun _ => c) u) (hv : Mild ξ g (fun _ => c) v)
    {t : ℝ} (ht : 0 < t) (x : Space d) :
    ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  (hu.through t).eq_constant (hv.through t) ht le_rfl x

end LevySHE
