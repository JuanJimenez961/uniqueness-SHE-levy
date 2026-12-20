module

public import LevySHE.Lag
public import LevySHE.Source

@[expose] public section

open LevyIntegration

/-!
# From the stopped pointwise estimate to finite p-energy

The only stochastic input in this module is the inequality for each output
point, integrated in probability. Its right hand side can be infinite.
-/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LevySHE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : HeatWindow} {a p l δ b : ℝ} {n : ℕ} {A : ST d × Ω → ℝ≥0∞} {U : Field d Ω}

theorem source_reweight (P : Measure Ω) (A : ST d × Ω → ℝ≥0∞) (n : ℕ)
    (hb : 0 < b) (y : ST d) :
    source P A 0 n y ≤ ENNReal.ofReal (Real.exp (b * ‖y.2‖^2)) * source P A b n y := by
  unfold source
  simp only [neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one]
  rw [mul_add, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    neg_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
  exact add_le_add le_rfl (le_mul_of_one_le_left' (by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.one_le_exp_iff]
    positivity))

theorem terminal_reweight (P : Measure Ω) (A : ST d × Ω → ℝ≥0∞) (n : ℕ)
    (hb : 0 < b) (x y : ST d) :
    ENNReal.ofReal (Real.exp (δ * ‖x.2‖^2)) *
      (terminalKernel d W a 0 0 l x y * source P A 0 n y) ≤
      terminalKernel d W a δ b l x y * source P A b n y := by
  unfold terminalKernel terminalIntegrand
  by_cases h : y.1 < x.1
  · simp only [h, ↓reduceIte, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul, mul_one]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (source_reweight P A n hb y))
  · simp [h]

omit [MeasurableSpace Ω] in
/-- This choice of c works for a = p as well as for a > p. -/
theorem weightedPower_le (hpa : p ≤ a) (hδ : 0 < δ)
    (w U : Field d Ω) (z : ST d × Ω) :
    weightedPower w (aux d (δ/(a-p+1))) U a p z ≤
      ENNReal.ofReal (Real.exp (δ * ‖z.1.2‖^2)) * ‖w z * U z‖ₑ ^ a := by
  have hd : 0 < a-p+1 := by linarith
  unfold weightedPower aux
  rw [ENNReal.div_eq_inv_mul, Real.eNorm_eq_ofReal (Real.exp_pos _).le,
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hpa),
    ← Real.exp_mul, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) le_rfl
  rw [show -(-(δ / (a-p+1)) * ‖z.1.2‖^2 * (a-p)) =
    (δ / (a-p+1) * (a-p)) * ‖z.1.2‖^2 by ring]
  exact mul_le_mul_of_nonneg_right
    (by rw [div_mul_eq_mul_div, div_le_iff₀ hd]; nlinarith) (sq_nonneg _)

/-- A localized version of (2.10) for almost every output. The function U
already includes the indicator of the stopped region. -/
def TerminalEstimate (P : Measure Ω) (A : ST d × Ω → ℝ≥0∞)
    (n : ℕ) (W : HeatWindow) (a l : ℝ) (U : Field d Ω) : Prop :=
  ∃ C : ℝ≥0, ∀ᵐ x ∂window d W.S,
    (∫⁻ ω, ‖weight d W l (x,ω) * U (x,ω)‖ₑ ^ a ∂P) ≤
      C * ∫⁻ y, terminalKernel d W a 0 0 l x y * source P A 0 n y ∂window d W.S

theorem TerminalEstimate.finite [IsProbabilityMeasure P] (hd : 0 < d)
    (hp : 0 < p) (hpa : p ≤ a) (has : a < 1 + 2 / (d : ℝ)) (hl : 0 ≤ l)
    (hA : Measurable A) (hU : Measurable U) (h : TerminalEstimate P A n W a l U) :
    energy ((window d W.S).prod P) (weight d W l) p U ≠ ∞ := by
  obtain ⟨δ,b,hδ,hb,C,hK⟩ := terminalKernel_mass W hd (hp.trans_le hpa) has
  obtain ⟨B,h⟩ := h
  let c := δ/(a-p+1)
  have hc : 0 < c := div_pos hδ (by linarith)
  refine finite_energy_of_higher hp hpa (measurable_aux d c).aemeasurable
    (aux_ne_zero d P W.S c) (aux_finite d P W.S hc hp) ?_
  let Z := weightedPower (weight d W l) (aux d c) U a p
  have hm : Measurable Z := (((measurable_weight d W l).mul hU).eNorm.pow_const a).div
    ((measurable_aux d c).eNorm.pow_const (a-p))
  change (∫⁻ z, Z z ∂(window d W.S).prod P) ≠ ∞
  rw [lintegral_prod _ hm.aemeasurable]
  have hi : ∀ᵐ x ∂window d W.S, (∫⁻ ω, Z (x,ω) ∂P) ≤
      B * ∫⁻ y, terminalKernel d W a δ b l x y * source P A b n y ∂window d W.S := by
    filter_upwards [h] with x hx
    refine (lintegral_mono fun ω => weightedPower_le hpa hδ (weight d W l) U (x,ω)).trans ?_
    simp only
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl hx).trans ?_
    rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (lintegral_mono (terminal_reweight P A n hb x))
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hi)
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (source_finite hA hb n W.S))
    (kernel_mass_bound (measurable_terminalKernel d W a δ b l) (measurable_source hA b n)
      (ae_of_all _ fun _ => le_rfl) (hK l hl))

end LevySHE
