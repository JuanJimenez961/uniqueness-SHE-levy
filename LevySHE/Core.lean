module

public import LevyIntegration.Moments
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open LevyIntegration

/-!
# Weighted estimates and contraction on a product measure space

This module develops the comparison of jump moments, Gaussian exponents
and the abstract contraction argument for any positive exponent.
All results apply to arbitrary real marks. The auxiliary bound for the higher
power is derived from a pointwise kernel estimate and an integrable source.
-/

/-!
Quadratic identities for the weighted heat kernel in (2.5) and (2.6).
These statements concern exponents only. They hold in every real inner product space.
-/

namespace LevySHE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Completing the square in (2.5), with θ = a / (a + r). -/
theorem gaussian_complete_square {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (x y : E) :
    ‖x‖ ^ 2 / a + ‖x - y‖ ^ 2 / r =
      ‖y‖ ^ 2 / (a + r) + ‖x - (a / (a + r)) • y‖ ^ 2 / (r * (a / (a + r))) := by
  have hθ : 0 < a / (a + r) := by positivity
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hθ]
  field_simp
  ring

/-- The reciprocal gap in (2.5). The hypotheses give the two variance bounds
`0 < a + r ≤ a + κ*r ≤ R` with `a = R - κ*t` and `r = t - s`. -/
theorem gaussian_reciprocal_gap {a r κ R : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hk : 1 ≤ κ) (hR : a + κ * r ≤ R) :
    (κ - 1) * r / R ^ 2 ≤ 1 / (a + r) - 1 / (a + κ * r) := by
  have h₁ : 0 < a + r := add_pos ha hr
  have h₂ : a + r ≤ a + κ * r := by nlinarith
  have h₃ := h₁.trans_le h₂
  have h₄ := h₃.trans_le hR
  calc
    _ ≤ (κ - 1) * r / ((a + r) * (a + κ * r)) := by
      apply div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hk) hr.le) (mul_pos h₁ h₃)
      rw [sq]
      exact mul_le_mul (h₂.trans hR) hR h₃.le h₄.le
    _ = _ := by
      field_simp
      ring

omit [InnerProductSpace ℝ E] in
/-- Spatial damping in the ratio of Gaussian exponential factors in (2.5). -/
theorem gaussian_spatial_damping {a r κ R : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hk : 1 ≤ κ) (hR : a + κ * r ≤ R) (y : E) :
    Real.exp (-‖y‖ ^ 2 / (2 * (a + r))) / Real.exp (-‖y‖ ^ 2 / (2 * (a + κ * r))) ≤
      Real.exp (-((κ - 1) / (2 * R ^ 2)) * r * ‖y‖ ^ 2) := by
  rw [← Real.exp_sub, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (gaussian_reciprocal_gap ha hr hk hR)
    (sq_nonneg ‖y‖)
  simp only [div_eq_mul_inv, mul_inv_rev] at h ⊢
  linarith

/-- The Cauchy–Schwarz inequality (2.6), obtained by dropping a nonnegative square. -/
theorem gaussian_terminal_bound {s t R T κ : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hRT : R < T) (hk : 1 ≤ κ) (ha : 0 < R - κ * t)
    (x y : E) :
    ‖y‖ ^ 2 / (T - s) ≤
      R / T * (‖x‖ ^ 2 / (R - κ * t) + ‖x - y‖ ^ 2 / (κ * (t - s))) := by
  have hk' : 0 < κ := by linarith
  have hr : 0 < κ * (t - s) := mul_pos hk' (sub_pos.mpr hst)
  have hR : 0 < R := by linarith [mul_pos hk' (hs.trans_lt hst)]
  have hT : 0 < T := hR.trans hRT
  have hst' : 0 < T - s := by nlinarith [mul_le_mul_of_nonneg_right hk (hs.trans hst.le)]
  rw [gaussian_complete_square ha hr x y]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (div_nonneg hR.le hT.le))
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  field_simp
  nlinarith [mul_nonneg (sq_nonneg ‖y‖)
    (mul_nonneg hs (show 0 ≤ T * κ - R by nlinarith))]

end LevySHE

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace LevySHE

/-- Condition (M) as an assumption on the jump measure alone. -/
def MomentComparison (ν : Measure ℝ) (a : ℝ) (C : ℝ≥0) : Prop :=
  ∀ r : ℝ≥0∞, 0 < r → r ≤ 1 →
    jumpMoment ν a r ≤ C * r ^ (a - 2) * jumpMoment ν 2 r

/-- In dimension one the choice a = 2 needs no comparison assumption. -/
theorem momentComparison_two (ν : Measure ℝ) : MomentComparison ν 2 1 := by
  intro r _ _
  simp

/-- The large and small integrand bounds used to prove (2.8). -/
theorem scaledMoment_le {ν : Measure ℝ} {p a : ℝ} {C : ℝ≥0}
    (hp : 0 < p) (hpa : p ≤ a) (hM : MomentComparison ν a C) (h : ℝ) :
    scaledMoment ν a h ≤ jumpMoment ν p 1 + C * scaledMoment ν 2 h := by
  rcases le_total ‖h‖ₑ 1 with hle | hge
  · refine le_trans ?_ le_self_add
    apply lintegral_mono
    intro z
    dsimp only
    rw [eNorm_mul]
    apply (ENNReal.rpow_le_rpow_of_exponent_ge (min_le_left _ _) hpa).trans
    exact ENNReal.rpow_le_rpow (min_le_min_left 1
      ((mul_le_mul' hle (le_refl ‖z‖ₑ)).trans_eq (one_mul _))) hp.le
  · have hn := (zero_lt_one.trans_le hge).ne'
    have h0 := eNorm_ne_zero.mp hn
    refine le_trans ?_ le_add_self
    rw [scaledMoment_eq ν (hp.le.trans hpa) h0, scaledMoment_eq ν (by norm_num : (0:ℝ) ≤ 2) h0]
    have hc := hM ‖h‖ₑ⁻¹ (pos_of_ne_zero (ENNReal.inv_ne_zero.mpr eNorm_ne_top))
      (ENNReal.inv_le_one.mpr hge)
    refine (mul_le_mul' le_rfl hc).trans_eq ?_
    have he : ‖h‖ₑ ^ a * (‖h‖ₑ⁻¹) ^ (a - 2) = ‖h‖ₑ ^ (2 : ℝ) := by
      rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg,
          ← ENNReal.rpow_add _ _ hn eNorm_ne_top]
      ring_nf
    rw [← he]
    ac_rfl

end LevySHE

namespace LevySHE

/-- Chong's strict lower bound on q gives the margin needed at k = d / q. -/
lemma chong_exponent_margin {d p q : ℝ}
    (hd : 0 < d) (hp : 0 < p) (hsub : p < 1 + 2 / d)
    (hchong : p / (2 + 2 / d - p) < q) :
    0 < q ∧ d * (p - 1) / 2 + (d / q) * (p - q) / 2 < 1 := by
  have hden : 0 < 2 + 2 / d - p := by linarith
  have hq := (div_pos hp hden).trans hchong
  refine ⟨hq, ?_⟩
  rw [div_lt_iff₀ hden] at hchong
  field_simp at hchong ⊢
  linarith

/-- A single spatial cutoff works for both terms of the truncated convolution.
The second inequality is ζ < 1. For p ≥ 1 the last inequality is ℓ < 2.
The drift term is absent when p < 1. -/
theorem exists_cutoff_exponent {d p q : ℝ}
    (hd : 0 < d) (hp : 0 < p) (hsub : p < 1 + 2 / d)
    (hchong : p / (2 + 2 / d - p) < q) (hqp : q ≤ p) :
    ∃ k : ℝ, d / q < k ∧ d * (p - 1) / 2 + k * (p - q) / 2 < 1 ∧
      (1 ≤ p → k * max (1 - q) 0 < 2) := by
  obtain ⟨hq, hmargin⟩ := chong_exponent_margin hd hp hsub hchong
  obtain ⟨k, hk, hz⟩ : ∃ k : ℝ, d / q < k ∧
      d * (p - 1) / 2 + k * (p - q) / 2 < 1 := by
    rcases hqp.eq_or_lt with heq | hlt
    · subst q
      exact ⟨d / p + 1, lt_add_one _, by simpa using hmargin⟩
    · have hgap := sub_pos.mpr hlt
      have hu : d / q < (2 - d * (p - 1)) / (p - q) :=
        (lt_div_iff₀ hgap).mpr (by linarith)
      obtain ⟨k, hk, hku⟩ := exists_between hu
      exact ⟨k, hk, by linarith [(lt_div_iff₀ hgap).mp hku]⟩
  refine ⟨k, hk, hz, ?_⟩
  intro hp1
  have hkpos := (div_pos hd hq).trans hk
  have hle : max (1 - q) 0 ≤ p - q :=
    max_le (by linarith) (sub_nonneg.mpr hqp)
  have hη := mul_nonneg hd.le (sub_nonneg.mpr hp1)
  linarith [mul_le_mul_of_nonneg_left hle hkpos.le]

end LevySHE

namespace LevySHE

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The weighted p-th power integral. For p below one no norm is needed. -/
noncomputable def energy (μ : Measure X) (w : X → ℝ) (p : ℝ) (f : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ‖w x * f x‖ₑ ^ p ∂μ

/-- The exponent reduction leading to (2.11). The Gaussian envelope
b = exp (-δ |x|² / (a-p+1)) in Weighted.lean also works when p = a.
Splitting at b also covers p below one. -/
theorem finite_energy_of_higher {p a : ℝ} (hp : 0 < p) (hpa : p ≤ a)
    {b w f : X → ℝ} (hb : AEMeasurable b μ) (hb0 : ∀ᵐ x ∂μ, b x ≠ 0)
    (hbfin : (∫⁻ x, ‖b x‖ₑ ^ p ∂μ) ≠ ∞)
    (ha : (∫⁻ x, ‖w x * f x‖ₑ ^ a / ‖b x‖ₑ ^ (a - p) ∂μ) ≠ ∞) :
    energy μ w p f ≠ ∞ := by
  have he : 0 ≤ a - p := sub_nonneg.mpr hpa
  have hfin := ENNReal.add_ne_top.mpr ⟨hbfin, ha⟩
  rw [← lintegral_add_left' (hb.eNorm.pow_const p)] at hfin
  refine ne_top_of_le_ne_top hfin (lintegral_mono_ae ?_)
  filter_upwards [hb0] with x hbx
  rcases le_total ‖w x * f x‖ₑ ‖b x‖ₑ with h | h
  · exact (ENNReal.rpow_le_rpow h hp.le).trans le_self_add
  · have hn := (ENNReal.rpow_pos_of_nonneg (pos_of_ne_zero (eNorm_ne_zero.mpr hbx)) he).ne'
    refine le_trans ?_ le_add_self
    apply (ENNReal.le_div_iff_mul_le (.inl hn)
      (.inl (ENNReal.rpow_ne_top_of_nonneg he eNorm_ne_top))).mpr
    refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h he)).trans ?_
    rw [← ENNReal.rpow_add_of_nonneg p (a - p) hp.le he, add_sub_cancel]

/-- Integrating a nonnegative kernel bound in the output variable.
Tonelli's theorem integrates (2.10) and gives the jump bound in (2.13). -/
theorem kernel_mass_bound {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [SFinite μ] [SFinite ν] {K : X → Y → ℝ≥0∞} {f : Y → ℝ≥0∞}
    {g : X → ℝ≥0∞} {c : ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) (hf : Measurable f)
    (hg : ∀ᵐ x ∂μ, g x ≤ ∫⁻ y, K x y * f y ∂ν)
    (hm : ∀ᵐ y ∂ν, (∫⁻ x, K x y ∂μ) ≤ c) :
    (∫⁻ x, g x ∂μ) ≤ c * ∫⁻ y, f y ∂ν := by
  refine (lintegral_mono_ae hg).trans ?_
  have h : Measurable (Function.uncurry fun x y => K x y * f y) :=
    hK.mul (hf.comp measurable_snd)
  rw [lintegral_lintegral_swap h.aemeasurable, ← lintegral_const_mul c hf]
  refine lintegral_mono_ae ?_
  filter_upwards [hm] with y hy
  have hKy : Measurable (fun x => K x y) := hK.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_mul_const (f y) hKy]
  exact mul_le_mul' hy le_rfl

/-- Restricting to an event cannot increase energy. -/
lemma energy_indicator_le (μ : Measure X) (w : X → ℝ) {p : ℝ} (hp : 0 < p)
    {D : Set X} {u v : X → ℝ} (h : ∀ᵐ x ∂μ, x ∈ D → u x = v x) :
    energy μ w p (D.indicator u) ≤ energy μ w p v := by
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  by_cases hd : x ∈ D
  · simp [Set.indicator_of_mem hd, hx hd]
  · simp [Set.indicator_of_notMem hd, ENNReal.zero_rpow_of_pos hp]

/-- Lipschitz comparison after a cutoff. The same weight multiplies both fields. -/
lemma energy_lipschitz (μ : Measure X) (w : X → ℝ) {p : ℝ} (hp : 0 < p)
    (D : Set X) (u v : X → ℝ) {σ : ℝ → ℝ} {L : ℝ≥0} (hσ : LipschitzWith L σ) :
    energy μ w p (D.indicator (fun x => σ (u x) - σ (v x))) ≤
      (L : ℝ≥0∞) ^ p * energy μ w p (D.indicator (fun x => u x - v x)) := by
  have hn : (L : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.coe_ne_top
  unfold energy
  rw [← lintegral_const_mul' _ _ hn]
  apply lintegral_mono
  intro x
  by_cases hd : x ∈ D
  · simp only [Set.indicator_of_mem hd]
    have h : ‖σ (u x) - σ (v x)‖ₑ ≤ (L : ℝ≥0∞) * ‖u x - v x‖ₑ := by
      simpa only [eDist_eq_eNorm_sub] using hσ (u x) (v x)
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, eNorm_mul, eNorm_mul,
      mul_left_comm (L : ℝ≥0∞)]
    exact ENNReal.rpow_le_rpow (mul_le_mul' le_rfl h) hp.le
  · simp [Set.indicator_of_notMem hd, ENNReal.zero_rpow_of_pos hp]

/-- A finite weighted p-energy that contracts strictly must vanish. -/
lemma ae_zero_of_energy_contraction {p : ℝ} (hp : 0 < p) {w f : X → ℝ}
    (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, w x ≠ 0) (hf : AEMeasurable f μ)
    (hfin : energy μ w p f ≠ ∞) {c : ℝ≥0∞} (hc : c < 1)
    (h : energy μ w p f ≤ c * energy μ w p f) : ∀ᵐ x ∂μ, f x = 0 := by
  have hzero : energy μ w p f = 0 := by
    by_contra hn
    exact (not_lt_of_ge h) (by simpa using ENNReal.mul_lt_mul_left hn hfin hc)
  have hz := (lintegral_eq_zero_iff' ((hw.mul hf).eNorm.pow_const p)).mp hzero
  filter_upwards [hz, hw0] with x hx hwx
  change ‖w x * f x‖ₑ ^ p = 0 at hx
  by_contra hfx
  exact (ENNReal.rpow_pos_of_nonneg
    (pos_of_ne_zero (eNorm_ne_zero.mpr (mul_ne_zero hwx hfx))) hp.le).ne' hx

/-- Deterministic localization and contraction. On the product of probability,
time and space, D n can be the part before the two stopping times. The weight,
operator output Y and contraction factor may vary with n.

The higher weighted moment, the identity on D n and the operator estimate
are inputs. The conclusion concerns the underlying measure μ. -/
theorem ae_eq_of_localized_contractions
    {u v : X → ℝ} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    {σ : ℝ → ℝ} {L : ℝ≥0} (hσ : LipschitzWith L σ)
    {p a : ℝ} (hp : 0 < p) (hpa : p ≤ a)
    {D : ℕ → Set X} (hm : ∀ n, MeasurableSet (D n))
    (hcover : ∀ᵐ x ∂μ, ∃ n, x ∈ D n)
    {w : ℕ → X → ℝ} (hw : ∀ n, AEMeasurable (w n) μ)
    (hpos : ∀ n, ∀ᵐ x ∂μ, w n x ≠ 0)
    {b : X → ℝ} (hb : AEMeasurable b μ) (hb0 : ∀ᵐ x ∂μ, b x ≠ 0)
    (hbfin : (∫⁻ x, ‖b x‖ₑ ^ p ∂μ) ≠ ∞)
    (hhigh : ∀ n, (∫⁻ x, ‖w n x * (D n).indicator (fun z => u z - v z) x‖ₑ ^ a /
      ‖b x‖ₑ ^ (a - p) ∂μ) ≠ ∞)
    {Y : ℕ → X → ℝ} (hmatch : ∀ n, ∀ᵐ x ∂μ, x ∈ D n → u x - v x = Y n x)
    {ε : ℕ → ℝ≥0∞} (hsmall : ∀ n, ε n * (L : ℝ≥0∞) ^ p < 1)
    (hop : ∀ n, energy μ (w n) p (Y n) ≤ ε n *
      energy μ (w n) p ((D n).indicator fun x => σ (u x) - σ (v x))) :
    u =ᵐ[μ] v := by
  let U := fun n => (D n).indicator fun x => u x - v x
  have hz : ∀ n, ∀ᵐ x ∂μ, U n x = 0 := by
    intro n
    have hu' : AEMeasurable (U n) μ := (hu.sub hv).indicator (hm n)
    have hfin : energy μ (w n) p (U n) ≠ ∞ :=
      finite_energy_of_higher hp hpa hb hb0 hbfin (hhigh n)
    apply ae_zero_of_energy_contraction hp (hw n) (hpos n) hu' hfin (hsmall n)
    calc
      _ ≤ energy μ (w n) p (Y n) := energy_indicator_le μ (w n) hp (hmatch n)
      _ ≤ _ := hop n
      _ ≤ ε n * ((L : ℝ≥0∞) ^ p * energy μ (w n) p (U n)) :=
        mul_le_mul' le_rfl (energy_lipschitz μ (w n) hp (D n) u v hσ)
      _ = _ := (mul_assoc _ _ _).symm
  filter_upwards [hcover, ae_all_iff.mpr hz] with x hx hz'
  obtain ⟨n, hn⟩ := hx
  exact sub_eq_zero.mp (by simpa only [U, Set.indicator_of_mem hn] using hz' n)

end LevySHE

namespace LevySHE

/-- The integrand on the left of the weighted a-moment estimate. -/
noncomputable def weightedPower {Z : Type*} (w b f : Z → ℝ) (a p : ℝ) (z : Z) : ℝ≥0∞ :=
  ‖w z * f z‖ₑ ^ a / ‖b z‖ₑ ^ (a - p)

/-- From a pointwise moment estimate to almost everywhere equality on the product space.

X is space-time, Ω carries the random fields and B indexes the source of
the positive kernel bound. In the application K includes the output weight
and the inverse spatial decay absorbed into the source. The expected source
mass is finite after stopping. The kernel mass and operator estimates must
be established separately for the stochastic convolution. -/
theorem ae_eq_of_kernel_estimates
    {X Ω B : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
    {μ : Measure X} {P : Measure Ω} {ν : Measure B}
    [SFinite μ] [IsProbabilityMeasure P] [SFinite ν]
    {u v : X × Ω → ℝ} (hu : Measurable u) (hv : Measurable v)
    {σ : ℝ → ℝ} {L : ℝ≥0} (hσ : LipschitzWith L σ)
    {p a : ℝ} (hp : 0 < p) (hpa : p ≤ a)
    {D : ℕ → Set (X × Ω)} (hm : ∀ n, MeasurableSet (D n))
    (hcover : ∀ᵐ z ∂μ.prod P, ∃ n, z ∈ D n)
    {w : ℕ → X × Ω → ℝ} (hw : ∀ n, Measurable (w n))
    (hpos : ∀ n, ∀ᵐ z ∂μ.prod P, w n z ≠ 0)
    {b : X × Ω → ℝ} (hb : Measurable b) (hb0 : ∀ᵐ z ∂μ.prod P, b z ≠ 0)
    (hbfin : (∫⁻ z, ‖b z‖ₑ ^ p ∂μ.prod P) ≠ ∞)
    {K : ℕ → X → B → ℝ≥0∞} (hK : ∀ n, Measurable (Function.uncurry (K n)))
    {C : ℕ → ℝ≥0} (hmass : ∀ n, ∀ᵐ y ∂ν, (∫⁻ x, K n x y ∂μ) ≤ C n)
    {f : ℕ → B → ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (hsource : ∀ n, (∫⁻ y, f n y ∂ν) ≠ ∞)
    (hpoint : ∀ n, ∀ᵐ x ∂μ,
      (∫⁻ ω, weightedPower (w n) b ((D n).indicator (u - v)) a p (x, ω) ∂P) ≤
        ∫⁻ y, K n x y * f n y ∂ν)
    {Y : ℕ → X × Ω → ℝ}
    (hmatch : ∀ n, ∀ᵐ z ∂μ.prod P, z ∈ D n → u z - v z = Y n z)
    {ε : ℕ → ℝ≥0∞} (hsmall : ∀ n, ε n * (L : ℝ≥0∞) ^ p < 1)
    (hop : ∀ n, energy (μ.prod P) (w n) p (Y n) ≤ ε n *
      energy (μ.prod P) (w n) p ((D n).indicator fun z => σ (u z) - σ (v z))) :
    u =ᵐ[μ.prod P] v := by
  refine ae_eq_of_localized_contractions hu.aemeasurable hv.aemeasurable hσ hp hpa
    hm hcover (fun n => (hw n).aemeasurable) hpos hb.aemeasurable hb0 hbfin ?_
    hmatch hsmall hop
  intro n
  let A := weightedPower (w n) b ((D n).indicator (u - v)) a p
  have hA : Measurable A := by
    exact (((hw n).mul ((hu.sub hv).indicator (hm n))).eNorm.pow_const a).div
      (hb.eNorm.pow_const (a - p))
  change (∫⁻ z, A z ∂μ.prod P) ≠ ∞
  rw [lintegral_prod A hA.aemeasurable]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hsource n))
    (kernel_mass_bound (hK n) (hf n) (hpoint n) (hmass n))

end LevySHE
