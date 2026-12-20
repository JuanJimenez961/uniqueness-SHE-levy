module

public import LevySHE.Core

@[expose] public section

open LevyIntegration

/-! Gaussian envelope used after (2.10). Both decay rates are uniform over 0 < r ≤ S. -/

namespace LevySHE

open Real

/-- The residual Gaussian decay in the input and increment variables. -/
noncomputable def envelopeRate (a c S : ℝ) : ℝ := a * c / (4 * (1 + S))

theorem envelopeRate_pos {a c S : ℝ} (ha : 0 < a) (hc : 0 < c) (hS : 0 < S) :
    0 < envelopeRate a c S := by
  unfold envelopeRate
  positivity

variable {E : Type*} [NormedAddCommGroup E]

/-- The triangle inequality leaves room for the growth rate δ = ac/2 in x.
This argument works in any real normed space. -/
theorem envelope_exponent_le {a c r S : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hr : 0 < r) (hrS : r ≤ S) (x y : E) :
    let b := envelopeRate a c S
    a*c/2 * ‖x‖^2 + (-c * ‖x‖^2 - c * ‖x-y‖^2/r) * a ≤
      -b * ‖y‖^2 + -b * ‖x-y‖^2/r := by
  have hS := hr.trans_le hrS
  let b := envelopeRate a c S
  have hb : 0 < b := envelopeRate_pos ha hc hS
  have h1 : 2 * b ≤ a*c/2 := by
    unfold b envelopeRate
    field_simp
    linarith
  have h2 : (2*r + 1) * b ≤ a*c := by
    unfold b envelopeRate
    field_simp
    linarith
  have htri : ‖y‖^2 ≤ 2 * ‖x‖^2 + 2 * ‖x-y‖^2 := by
    have hy : ‖y‖ ≤ ‖x‖ + ‖x-y‖ := by simpa using norm_sub_le x (x-y)
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hy
    nlinarith [sq_nonneg (‖x‖ - ‖x-y‖)]
  change _ ≤ -b * ‖y‖^2 + -b * ‖x-y‖^2/r
  have h3 := mul_le_mul_of_nonneg_left htri hb.le
  have h4 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖)
  have h5 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖x-y‖)
  field_simp
  linarith [mul_le_mul_of_nonneg_right h3 hr.le, mul_le_mul_of_nonneg_right h4 hr.le]

/-- Raise the bound (2.7) to any positive power a and absorb a growing
Gaussian weight. The remaining factor is the integrable Gaussian envelope. -/
theorem weighted_envelope_le (d : ℕ) {a c r S C J : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hr : 0 < r) (hrS : r ≤ S)
    (hC : 0 ≤ C) (x y : E) (hJ : 0 ≤ J)
    (h : J ≤ C * r ^ (-(d:ℝ)/2) * exp (-c * ‖x‖^2 - c * ‖x-y‖^2 / r)) :
    let b := envelopeRate a c S
    exp (a*c/2 * ‖x‖^2) * J ^ a ≤
      C ^ a * exp (-b * ‖y‖^2) * (r ^ (-a * (d:ℝ)/2) * exp (-b * ‖x-y‖^2/r)) := by
  dsimp only
  have he := Real.exp_le_exp.mpr (envelope_exponent_le ha hc hr hrS x y)
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hJ h ha.le) (exp_pos _).le).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC (by positivity),
    ← Real.rpow_mul hr.le, ← Real.exp_mul]
  rw [show -(d:ℝ)/2 * a = -a * (d:ℝ)/2 by ring]
  rw [Real.exp_add, Real.exp_add] at he
  have hl := mul_le_mul_of_nonneg_left he
    (show 0 ≤ C ^ a * r ^ (-a * (d:ℝ)/2) by positivity)
  linarith

end LevySHE
