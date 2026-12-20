module

public import LevySHE.Window
public import LevySHE.Temporal

@[expose] public section

open LevyIntegration

/-!
# A translation-invariant majorant for the damped heat convolution

On each interior interval the variance has a positive lower bound m = R - κS.
Part of the spatial damping absorbs the shift in (2.5), of size at most
(t-s)‖y‖/m. The remaining damping controls polynomial growth.
-/

open Real
open scoped NNReal

namespace LevySHE

variable {d : ℕ}

private lemma shifted_distance {r θ : ℝ} (hθ : θ ≤ 1) (hshift : 1 - θ ≤ r)
    (x y : Space d) :
    ‖x - y‖^2 ≤ 2 * ‖x - θ • y‖^2 + 2 * r^2 * ‖y‖^2 := by
  have h1 := norm_sub_le (x - θ • y) ((1-θ) • y)
  rw [sub_smul, one_smul, sub_sub_sub_cancel_right] at h1
  have h2 : ‖x-y‖ ≤ ‖x - θ • y‖ + r * ‖y‖ := by
    refine h1.trans (add_le_add le_rfl ?_)
    rw [show y - θ • y = (1-θ) • y by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hθ)]
    exact mul_le_mul_of_nonneg_right hshift (norm_nonneg _)
  have hsq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h2)).mpr h2
  nlinarith [sq_nonneg (‖x - θ • y‖ - r * ‖y‖)]

private lemma shifted_exp {b g r θ l m : ℝ} (hr : 0 < r) (hθ0 : 0 < θ)
    (hθ : θ ≤ 1) (hm : 0 < m) (hshift : 1 - θ ≤ r/m)
    (hg : 0 < g) (hg1 : g ≤ 1/4) (hg2 : g ≤ b*m^2/4) (x y : Space d) :
    exp (-l*r - b*r*‖y‖^2) * exp (-‖x-θ • y‖^2/(2*(r*θ))) ≤
    exp (-l*r) * exp (-(b/2)*r*‖y‖^2) * exp (-g*‖x-y‖^2/r) := by
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h1 : -‖x-θ • y‖^2/(2*(r*θ)) ≤ -‖x-θ • y‖^2/(2*r) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.le hθ) (by norm_num))
  refine (add_le_add le_rfl h1).trans ?_
  have h2 := mul_le_mul_of_nonneg_left (shifted_distance hθ hshift x y) hg.le
  have h3 := mul_le_mul_of_nonneg_right hg1 (sq_nonneg ‖x-θ • y‖)
  have h4 := mul_le_mul_of_nonneg_right hg2 (mul_nonneg (sq_nonneg (r/m)) (sq_nonneg ‖y‖))
  rw [show b*m^2/4 * ((r/m)^2 * ‖y‖^2) = b/4 * (r^2 * ‖y‖^2) by field_simp] at h4
  field_simp
  linarith

private lemma shift_normalization (d : ℕ) {r θ q : ℝ} (hr : 0 < r)
    (hq : 0 < q) (hθ : q ≤ θ) :
    (2*π*(r*θ)) ^ (-(d:ℝ)/2) ≤
      (2*π*q) ^ (-(d:ℝ)/2) * r ^ (-(d:ℝ)/2) := by
  rw [← Real.mul_rpow (by positivity) hr.le]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num))
  rw [mul_assoc (2*π), mul_comm q r]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ hr.le) (by positivity)

private theorem shifted_majorant (d : ℕ) (W : HeatWindow) :
    ∃ b g A : ℝ, 0 < b ∧ 0 < g ∧ 0 < A ∧
      ∀ l t s : ℝ, 0 ≤ s → s < t → t ≤ W.S → ∀ x y : Space d,
        heatWeight d W.R W.κ l t x / heatWeight d W.R W.κ l s y *
          heat d (t-s) (x-y) ≤
        A * (t-s) ^ (-(d:ℝ)/2) * exp (-l*(t-s)) * exp (-b*(t-s)*‖y‖^2) *
          exp (-g*‖x-y‖^2/(t-s)) := by
  let m := W.R - W.κ*W.S
  have hm : 0 < m := W.margin
  have hκ : 0 < W.κ := zero_lt_one.trans W.hκ
  have hR : 0 < W.R := (mul_pos hκ W.hS).trans (sub_pos.mp W.margin)
  let q := m/W.R
  have hq : 0 < q := div_pos hm hR
  let b := (W.κ-1)/(2*W.R^2)
  have hb : 0 < b := div_pos (sub_pos.mpr W.hκ) (by positivity)
  let g := min (1/4) (b*m^2/4)
  have hg : 0 < g := lt_min (by norm_num) (by positivity)
  refine ⟨b/2, g, q ^ (-(d:ℝ)/2) * (2*π*q) ^ (-(d:ℝ)/2), by positivity, hg,
    by positivity, ?_⟩
  intro l t s hs hst ht x y
  let r := t-s
  have hr : 0 < r := sub_pos.mpr hst
  let a := W.R-W.κ*t
  have ha : m ≤ a := sub_le_sub_left (mul_le_mul_of_nonneg_left ht hκ.le) _
  let θ := a / (a+r)
  have hθ : q ≤ θ ∧ θ ≤ 1 := heat_theta_bounds hs hst ht W.hκ W.margin
  have hshift : 1 - θ ≤ r/m := by
    have h0 : 0 < a+r := add_pos (hm.trans_le ha) hr
    unfold θ
    rw [show 1 - a/(a+r) = r/(a+r) by field_simp; ring]
    exact div_le_div_of_nonneg_left hr.le hm (ha.trans (le_add_of_nonneg_right hr.le))
  have he := shifted_exp (l := l) hr (hq.trans_le hθ.1) hθ.2 hm hshift hg
    (min_le_left _ _) (show g ≤ b*m^2/4 from min_le_right _ _) x y
  have hn := shift_normalization d hr hq hθ.1
  refine (heatWeight_ratio_le d l hs hst ht W.hκ W.margin x y).trans ?_
  change q ^ (-(d:ℝ)/2) * exp (-l*r - b*r*‖y‖^2) *
    ((2*π*(r*θ)) ^ (-(d:ℝ)/2) * exp (-‖x - θ • y‖^2/(2*(r*θ)))) ≤ _
  rw [mul_mul_mul_comm]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hn (by positivity)) he
    (by positivity) (by positivity)).trans_eq ?_
  unfold r
  ring

/-- Polynomial growth absorbed by the spatial weight. The constants are uniform
in both times, both spatial arguments and the temporal parameter l. -/
theorem weighted_pointwise_bound (d : ℕ) {p β : ℝ} (W : HeatWindow) (hp : 0 < p)
    (hβ : 0 ≤ β) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ≥0,
      ∀ l t s : ℝ, 0 ≤ s → s < t → t ≤ W.S → ∀ x y : Space d,
        (heatWeight d W.R W.κ l t x / heatWeight d W.R W.κ l s y *
          heat d (t-s) (x-y)) ^ p * (1+‖y‖) ^ β ≤
        (C : ℝ) * (exp (-p*l*(t-s)) * (t-s) ^ (-p*(d:ℝ)/2 - β/2) *
          exp (-c*‖x-y‖^2 / (t-s))) := by
  obtain ⟨b,g,A,hb,hg,hA,hmaj⟩ := shifted_majorant d W
  let D := exp (β * Real.sqrt W.S + β^2 / (4 * (p*b)))
  have hD : 0 < D := exp_pos _
  refine ⟨p*g, mul_pos hp hg, ⟨A^p * D, by positivity⟩, ?_⟩
  intro l t s hs hst ht x y
  have hr := sub_pos.mpr hst
  have hpoly := polynomial_gaussian_bound hβ (mul_pos hp hb) hr
    (show t-s ≤ W.S by linarith) ‖y‖
  rw [abs_of_nonneg (norm_nonneg _)] at hpoly
  have hwt : 0 < heatWeight d W.R W.κ l t x := heatWeight_pos _ (W.variance_pos ht) _
  have hws : 0 < heatWeight d W.R W.κ l s y :=
    heatWeight_pos _ (W.variance_pos (hst.le.trans ht)) _
  have hK := mul_pos (div_pos hwt hws) (heat_pos d hr (x-y))
  have h := Real.rpow_le_rpow hK.le (hmaj l t s hs hst ht x y) hp.le
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hr.le, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul]
  rw [show -(d:ℝ)/2 * p = -p*(d:ℝ)/2 by ring,
      show -l*(t-s)*p = -p*l*(t-s) by ring,
      show -b*(t-s)*‖y‖^2*p = -(p*b)*(t-s)*‖y‖^2 by ring,
      show -g*‖x-y‖^2/(t-s)*p = -(p*g)*‖x-y‖^2/(t-s) by ring,
      sub_eq_add_neg (-p*(d:ℝ)/2), Real.rpow_add hr]
  have hp' := mul_le_mul_of_nonneg_left hpoly
    (show 0 ≤ A^p * (t-s)^(-p*(d:ℝ)/2) * exp (-p*l*(t-s)) *
      exp (-(p*g)*‖x-y‖^2/(t-s)) by positivity)
  change _ ≤ A^p * D * (exp (-p*l*(t-s)) * ((t-s)^(-p*(d:ℝ)/2) * (t-s)^(-(β/2))) *
    exp (-(p*g)*‖x-y‖^2/(t-s)))
  unfold D
  linarith

end LevySHE
