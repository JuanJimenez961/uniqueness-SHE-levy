module

public import LevySHE.Core
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

open LevyIntegration

/-!
# Spatial damping and the time integrals in the contraction estimate

The two choices of parameters are (p, ζ) for the jumps and (1, ℓ / 2)
for the drift. Only the upper bound ζ < 1 matters at the origin.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace LevySHE

/-- The polynomial growth of the truncated moments costs a factor r^(-a/2).
The constant is uniform in y and in r ∈ (0,S]. -/
theorem polynomial_gaussian_bound {a c r S : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hr : 0 < r) (hrS : r ≤ S) (y : ℝ) :
    (1 + |y|) ^ a * Real.exp (-c * r * |y| ^ 2) ≤
      Real.exp (a * Real.sqrt S + a ^ 2 / (4 * c)) * r ^ (-(a / 2)) := by
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hs' : 0 < (Real.sqrt r) ^ a := Real.rpow_pos_of_pos hs _
  have hscale : r ^ (-(a / 2)) = ((Real.sqrt r) ^ a)⁻¹ := by
    rw [Real.rpow_neg hr.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
    ring_nf
  rw [hscale, ← div_eq_mul_inv, le_div_iff₀ hs', mul_right_comm,
    ← Real.mul_rpow (by positivity) hs.le, Real.rpow_def_of_pos (by positivity : 0 < (1 + |y|) * Real.sqrt r),
    ← Real.exp_add, Real.exp_le_exp]
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + |y|) * Real.sqrt r)
  have hquad : a * (Real.sqrt r * |y|) - c * r * |y| ^ 2 ≤ a ^ 2 / (4 * c) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * c)).mpr
    have hsq := sq_nonneg (a - 2 * c * Real.sqrt r * |y|)
    ring_nf at hsq
    rw [Real.sq_sqrt hr.le] at hsq
    linarith
  linarith [mul_le_mul_of_nonneg_right hlog ha,
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrS) ha]

private lemma temporal_integrable_Ioi {p l ζ : ℝ} (hp : 0 < p) (hl : 0 < l) (hz : ζ < 1) :
    IntegrableOn (fun r : ℝ => Real.exp (-p * l * r) * r ^ (-ζ)) (Ioi 0) := by
  simpa only [Real.rpow_one, neg_mul, mul_comm (Real.exp _)] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < -ζ)
      (show (0 : ℝ) < 1 by norm_num) (mul_pos hp hl))

/-- Finiteness on any time interval, also when ζ is negative. -/
theorem temporal_integrable (S : ℝ) {p l ζ : ℝ} (hp : 0 < p) (hl : 0 < l) (hz : ζ < 1) :
    IntegrableOn (fun r : ℝ => Real.exp (-p * l * r) * r ^ (-ζ)) (Ioo 0 S) :=
  (temporal_integrable_Ioi hp hl hz).mono_set Ioo_subset_Ioi_self

/-- Integrating over the whole positive axis gives the jump decay rate in (2.13). -/
theorem temporal_le_gamma (S : ℝ) {p l ζ : ℝ} (hp : 0 < p) (hl : 0 < l) (hz : ζ < 1) :
    (∫ r in Ioo (0 : ℝ) S, Real.exp (-p * l * r) * r ^ (-ζ)) ≤
      (p * l) ^ (-(1 - ζ)) * Real.Gamma (1 - ζ) := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun r => Real.exp (-p * l * r) * r ^ (-ζ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hr) _)
  refine (setIntegral_mono_set (temporal_integrable_Ioi hp hl hz) hn
    (Eventually.of_forall fun r (h : r ∈ Ioo 0 S) => h.1)).trans_eq ?_
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hz) (mul_pos hp hl)
  rw [show 1 - ζ - 1 = -ζ by ring, one_div, Real.inv_rpow (mul_pos hp hl).le] at he
  simpa only [neg_mul, mul_comm (Real.exp _), Real.rpow_neg (mul_pos hp hl).le] using he

/-- The coefficient of the convolution bound tends to zero as l increases. -/
theorem temporal_tendsto_zero (S : ℝ) {p ζ : ℝ} (hp : 0 < p) (hz : ζ < 1) :
    Tendsto (fun l : ℝ => ∫ r in Ioo (0 : ℝ) S, Real.exp (-p * l * r) * r ^ (-ζ))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun l : ℝ => (p * l) ^ (-(1 - ζ)) * Real.Gamma (1 - ζ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, id, zero_mul] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hz)).comp
        (tendsto_id.const_mul_atTop hp)).mul_const (Real.Gamma (1 - ζ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · apply Eventually.of_forall
    intro l
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr.1.le _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
    exact temporal_le_gamma S hp hl hz

open scoped NNReal ENNReal

/-- The jump and drift rates. The constants may depend on the cutoff, but
are fixed as the time weight l varies. The drift is absent when p < 1. -/
noncomputable def convolutionBound (S p ζ ℓ : ℝ) (Cj Cv : ℝ≥0) (l : ℝ) : ℝ :=
  (Cj : ℝ) * (∫ r in Ioo (0 : ℝ) S, Real.exp (-p * l * r) * r ^ (-ζ)) +
    if 1 ≤ p then
      (Cv : ℝ) * (∫ r in Ioo (0 : ℝ) S, Real.exp (-1 * l * r) * r ^ (-(ℓ / 2))) ^ p
    else 0

/-- Decay of the combined contraction coefficient in (2.14). -/
theorem convolutionBound_tendsto_zero (S : ℝ) {p ζ ℓ : ℝ}
    (hp : 0 < p) (hz : ζ < 1) (he : 1 ≤ p → ℓ < 2) (Cj Cv : ℝ≥0) :
    Tendsto (convolutionBound S p ζ ℓ Cj Cv) atTop (𝓝 0) := by
  unfold convolutionBound
  have hj := (temporal_tendsto_zero S hp hz).const_mul (Cj : ℝ)
  by_cases hp1 : 1 ≤ p
  · have hℓ : ℓ / 2 < 1 := by linarith [he hp1]
    have hv := ((temporal_tendsto_zero S zero_lt_one hℓ).rpow_const
      (Or.inr hp.le)).const_mul (Cv : ℝ)
    simpa only [hp1, ite_true, Real.zero_rpow hp.ne', mul_zero, add_zero]
      using hj.add hv
  · simpa only [hp1, ite_false, add_zero, mul_zero] using hj

/-- Eventual strict contraction, in the extended nonnegative reals used
for weighted energies. No smallness of the Lipschitz constant is required. -/
theorem convolutionBound_eventually_small (S : ℝ) {p ζ ℓ : ℝ}
    (hp : 0 < p) (hz : ζ < 1) (he : 1 ≤ p → ℓ < 2) (Cj Cv L : ℝ≥0) :
    ∀ᶠ l : ℝ in atTop,
      ENNReal.ofReal (convolutionBound S p ζ ℓ Cj Cv l) * (L : ℝ≥0∞) ^ p < 1 := by
  have ht := ENNReal.tendsto_ofReal (convolutionBound_tendsto_zero S hp hz he Cj Cv)
  have hL : (L : ℝ≥0∞) ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.coe_ne_top
  have h := ENNReal.Tendsto.mul_const ht (.inr hL)
  exact h.eventually_lt_const (by simp)

/-- The same k works for all finite choices of the cutoff constants. -/
theorem exists_cutoff_eventually_small {d p q : ℝ}
    (hd : 0 < d) (hp : 0 < p) (hsub : p < 1 + 2 / d)
    (hchong : p / (2 + 2 / d - p) < q) (hqp : q ≤ p) :
    ∃ k : ℝ, d / q < k ∧ d * (p - 1) / 2 + k * (p - q) / 2 < 1 ∧
      (1 ≤ p → k * max (1 - q) 0 < 2) ∧
      ∀ (S : ℝ) (Cj Cv L : ℝ≥0), ∀ᶠ l : ℝ in atTop,
        ENNReal.ofReal (convolutionBound S p (d * (p - 1) / 2 + k * (p - q) / 2)
          (k * max (1 - q) 0) Cj Cv l) * (L : ℝ≥0∞) ^ p < 1 := by
  obtain ⟨k, hk, hz, he⟩ :=
    LevySHE.exists_cutoff_exponent hd hp hsub hchong hqp
  exact ⟨k, hk, hz, he, fun S => convolutionBound_eventually_small S hp hz he⟩

end LevySHE
