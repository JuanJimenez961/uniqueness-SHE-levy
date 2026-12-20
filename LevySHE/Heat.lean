module

public import LevySHE.Core
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

open LevyIntegration

/-!
The Gaussian formulas below are used only for positive time differences.
The vector space is arbitrary. For the kernel on ℝᵈ take E = EuclideanSpace ℝ (Fin d).
-/

namespace LevySHE

open Real

variable {E : Type*} [NormedAddCommGroup E]

/-- Normalized heat kernel at positive times. -/
noncomputable def heat (d : ℕ) (t : ℝ) (x : E) : ℝ :=
  (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * t))

/-- Weight on the time interval where R - κt > 0. -/
noncomputable def heatWeight (d : ℕ) (R κ l t : ℝ) (x : E) : ℝ :=
  Real.exp (-l * t) * heat d (R - κ * t) x

theorem heat_pos (d : ℕ) {t : ℝ} (ht : 0 < t) (x : E) : 0 < heat d t x := by
  unfold heat
  positivity

theorem heatWeight_pos (d : ℕ) {R κ l t : ℝ} (ha : 0 < R - κ * t) (x : E) :
    0 < heatWeight d R κ l t x :=
  mul_pos (Real.exp_pos _) (heat_pos d ha x)

private lemma norm_ratio (d : ℕ) {a b A B : ℝ} (ha : 0 < a) (haA : a ≤ A)
    (hB : 0 < B) (hBb : B ≤ b) :
    (2 * π * A) ^ (-(d : ℝ) / 2) / (2 * π * B) ^ (-(d : ℝ) / 2) ≤
      (a / b) ^ (-(d : ℝ) / 2) := by
  have hA := ha.trans_le haA
  have hb := hB.trans_le hBb
  rw [← Real.div_rpow (by positivity) (by positivity), mul_div_mul_left A B (by positivity)]
  apply Real.rpow_le_rpow_of_nonpos (div_pos ha hb) (div_le_div₀ hA.le haA hB hBb)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num)

variable [InnerProductSpace ℝ E]

/-- Gaussian product with the normalization factors in (2.5). -/
theorem heat_complete_square (d : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (x y : E) :
    heat d a x * heat d r (x-y) =
      heat d (a+r) y * heat d (r * (a / (a+r))) (x - (a / (a+r)) • y) := by
  have hid : 2 * π * a * (2 * π * r) = 2 * π * (a+r) * (2 * π * (r * (a / (a+r)))) := by
    field_simp
  have he : -‖x‖ ^ 2 / (2*a) + -‖x-y‖ ^ 2 / (2*r) =
      -‖y‖ ^ 2 / (2*(a+r)) + -‖x - (a / (a+r)) • y‖ ^ 2 / (2*(r * (a / (a+r)))) := by
    have h := gaussian_complete_square ha hr x y
    simp only [div_eq_mul_inv, mul_inv_rev] at h ⊢
    linarith
  unfold heat
  rw [mul_mul_mul_comm, mul_mul_mul_comm ((2 * π * (a + r)) ^ (-(d : ℝ) / 2)),
    ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity), hid, ← Real.exp_add, ← Real.exp_add, he]

/-- The identity for K in (2.5). -/
theorem heatWeight_ratio_eq (d : ℕ) {R κ s t : ℝ} (l : ℝ)
    (ha : 0 < R - κ*t) (hst : s < t) (x y : E) :
    let r := t - s
    let a := R - κ*t
    let θ := a / (a+r)
    heatWeight d R κ l t x / heatWeight d R κ l s y * heat d r (x-y) =
      Real.exp (-l * r) * (heat d (a+r) y / heat d (R - κ*s) y) *
        heat d (r * θ) (x - θ • y) := by
  dsimp only
  unfold heatWeight
  rw [mul_div_mul_comm, ← Real.exp_sub, ← mul_sub]
  have h := heat_complete_square d ha (sub_pos.mpr hst) x y
  simp only [div_eq_mul_inv]
  simp only [div_eq_mul_inv] at h
  linear_combination Real.exp (-l * (t-s)) * (heat d (R-κ*s) y)⁻¹ * h

/-- The two-sided bounds on θ used to integrate K. -/
theorem heat_theta_bounds {R κ s t S : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ S) (hk : 1 < κ) (ha : 0 < R - κ*S) :
    let θ := (R - κ*t) / (R - κ*t + (t-s))
    (R - κ*S) / R ≤ θ ∧ θ ≤ 1 := by
  have hk' : 0 < κ := by linarith
  have h1 : R - κ*S ≤ R - κ*t := by nlinarith
  have h2 := ha.trans_le h1
  have h3 := add_pos h2 (sub_pos.mpr hst)
  have h4 : R - κ*t + (t-s) ≤ R := by nlinarith [mul_nonneg (sub_nonneg.mpr hk.le) (hs.trans hst.le)]
  exact ⟨div_le_div₀ h2.le h1 h3 h4, (div_le_one h3).mpr (by linarith)⟩

/-- Full normalized bound (2.5). The constant is independent of l, t, s, x and y. -/
theorem heatWeight_ratio_le (d : ℕ) {R κ s t S : ℝ} (l : ℝ)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ S) (hk : 1 < κ) (ha : 0 < R - κ*S)
    (x y : E) :
    let r := t-s
    let a := R-κ*t
    let θ := a / (a+r)
    heatWeight d R κ l t x / heatWeight d R κ l s y * heat d r (x-y) ≤
      ((R-κ*S) / R) ^ (-(d : ℝ) / 2) *
        Real.exp (-l*r - ((κ-1) / (2 * R^2)) * r * ‖y‖^2) *
        heat d (r * θ) (x - θ • y) := by
  have hk' : 0 < κ := by linarith
  have h1 : R - κ*S ≤ R - κ*t := by nlinarith
  have h2 := ha.trans_le h1
  have hr := sub_pos.mpr hst
  have hab : R-κ*s = (R-κ*t)+κ*(t-s) := by ring
  have hR : (R-κ*t)+κ*(t-s) ≤ R := by nlinarith
  have hRpos := (add_pos h2 (mul_pos hk' hr)).trans_le hR
  have hg := gaussian_spatial_damping h2 hr hk.le hR y
  have hn := norm_ratio d ha (h1.trans (le_add_of_nonneg_right hr.le))
    (add_pos h2 (mul_pos hk' hr)) hR
  dsimp only
  rw [heatWeight_ratio_eq d l h2 hst, hab, sub_eq_add_neg (-l * (t - s)), Real.exp_add]
  rw [mul_left_comm (((R-κ*S)/R)^(-(d:ℝ)/2)), ← neg_mul, ← neg_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    (heat_pos d (by positivity) _).le
  unfold heat
  rw [mul_div_mul_comm]
  exact mul_le_mul hn hg (by positivity) (by positivity)

/-- A common positive exponent in the spatial decay estimates of (2.7). -/
noncomputable def terminalDecay (R T : ℝ) : ℝ :=
  min ((1 - R/T) / 2 / R) ((1 - R/T) / 2)

theorem terminalDecay_pos {R T : ℝ} (hR : 0 < R) (hRT : R < T) :
    0 < terminalDecay R T := by
  have hh : 0 < 1 - R / T := sub_pos.mpr ((div_lt_one (hR.trans hRT)).mpr hRT)
  unfold terminalDecay
  exact lt_min (by positivity) (by positivity)

private theorem terminal_exponent {s t R T κ l : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hRT : R < T) (hk : 1 ≤ κ)
    (ha : 0 < R - κ * t) (hl : 0 ≤ l) (x y : E) :
    -l*t + -‖x‖^2/(2*(R-κ*t)) + -‖x-y‖^2/(2*(t-s)) - -‖y‖^2/(2*(T-s)) ≤
      -terminalDecay R T * ‖x‖^2 - terminalDecay R T * ‖x-y‖^2/(t-s) := by
  have ht := hs.trans_lt hst
  have hr := sub_pos.mpr hst
  have hk' : 0 < κ := by linarith
  have ha' : R - κ*t ≤ R := sub_le_self _ (mul_nonneg hk'.le ht.le)
  have hR := ha.trans_le ha'
  have hT := hR.trans hRT
  have hδ : 0 < (1-R/T)/2 :=
    half_pos (sub_pos.mpr ((div_lt_one hT).mpr hRT))
  have hdiff := div_le_div_of_nonneg_left (sq_nonneg ‖x-y‖) hr
    (le_mul_of_one_le_left hr.le hk)
  have h1 := gaussian_terminal_bound hs hst hRT hk ha x y
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiff)
    (div_nonneg hR.le hT.le))
  have h3 : terminalDecay R T * ‖x‖^2 ≤ (1-R/T)/2 * (‖x‖^2 / (R-κ*t)) := by
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg ‖x‖)).trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) ha ha') hδ.le
  have h4 := mul_le_mul_of_nonneg_right
    (show terminalDecay R T ≤ (1-R/T)/2 from min_le_right _ _)
    (div_nonneg (sq_nonneg ‖x-y‖) hr.le)
  have h5 := mul_nonneg hl ht.le
  simp only [div_eq_mul_inv, mul_inv_rev] at h2 h3 h4 ⊢
  linarith

/-- Full normalized bound (2.7). Both constants depend only on d, R, S, T and κ.
It suffices to take κ ≥ 1 for this bound. -/
theorem heat_terminal_le (d : ℕ) {s t R S T κ l : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ S) (hRT : R < T) (hk : 1 ≤ κ)
    (ha : 0 < R - κ * S) (hl : 0 ≤ l) (x y : E) :
    heatWeight d R κ l t x * heat d (t-s) (x-y) / heat d (T-s) y ≤
      (((R-κ*S)/T) ^ (-(d : ℝ)/2) * (2*π) ^ (-(d : ℝ)/2)) *
      (t-s) ^ (-(d : ℝ)/2) *
      Real.exp (-terminalDecay R T * ‖x‖^2 - terminalDecay R T * ‖x-y‖^2/(t-s)) := by
  have hk' : 0 < κ := by linarith
  have hr := sub_pos.mpr hst
  have h1 : R - κ*S ≤ R - κ*t := by nlinarith
  have h2 := ha.trans_le h1
  have h3 : t ≤ R := by nlinarith [le_mul_of_one_le_left (hs.trans hst.le) hk]
  have h4 : 0 < T-s := sub_pos.mpr (hst.trans (h3.trans_lt hRT))
  have hT := h4.trans_le (sub_le_self T hs)
  have hn := norm_ratio d ha h1 h4 (sub_le_self T hs)
  have he := Real.exp_le_exp.mpr (terminal_exponent hs hst hRT hk h2 hl x y)
  let q := -(d : ℝ) / 2
  calc
    _ = ((2 * π * (R-κ*t)) ^ q / (2 * π * (T-s)) ^ q) * (2*π*(t-s)) ^ q *
        Real.exp (-l*t + -‖x‖^2/(2*(R-κ*t)) + -‖x-y‖^2/(2*(t-s)) -
          -‖y‖^2/(2*(T-s))) := by
            unfold heatWeight heat q
            rw [Real.exp_sub, Real.exp_add, Real.exp_add]
            ring
    _ ≤ (((R-κ*S)/T) ^ q * (2*π*(t-s)) ^ q) *
        Real.exp (-terminalDecay R T * ‖x‖^2 - terminalDecay R T * ‖x-y‖^2/(t-s)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hn (by positivity)) he (Real.exp_pos _).le
        (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (show 0 ≤ 2*π by positivity) hr.le, ← mul_assoc]

end LevySHE
