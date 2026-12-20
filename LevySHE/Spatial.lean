module

public import LevySHE.Heat
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section

open LevyIntegration

/-!
# Spatial and temporal integrals of the Gaussian bound

Lebesgue measure on Euclidean space is used throughout. The exact spatial
mass is independent of the center. The remaining time integral is finite
for a < 1 + 2/d, including a below one.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LevySHE

variable {d : ℕ} {c r S a : ℝ}

/-- The mass of the Gaussian at time lag r, translated by y. -/
theorem gaussian_spatial_integral (hc : 0 < c) (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin d)) :
    (∫ x, Real.exp (-c * ‖x - y‖ ^ 2 / r)) =
      (Real.pi / c) ^ ((d : ℝ) / 2) * r ^ ((d : ℝ) / 2) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := EuclideanSpace ℝ (Fin d)) (div_pos hc hr)
  rw [finrank_euclideanSpace_fin, div_div_eq_mul_div, mul_div_right_comm,
      Real.mul_rpow (by positivity) hr.le] at h
  rw [← h, ← integral_sub_right_eq_self
    (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-(c / r) * ‖x‖ ^ 2)) y]
  congr 1
  funext x
  congr 1
  ring

/-- Spatial integration gives the time singularity after (2.10). -/
theorem gaussian_envelope_mass (hc : 0 < c) (hr : 0 < r) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ x, ENNReal.ofReal (r ^ (-a * d / 2) * Real.exp (-c * ‖x - y‖ ^ 2 / r))) =
      ENNReal.ofReal ((Real.pi / c) ^ ((d : ℝ) / 2) * r ^ (-(d : ℝ) * (a - 1) / 2)) := by
  have hi : (∫ x, r ^ (-a * d / 2) * Real.exp (-c * ‖x - y‖ ^ 2 / r)) =
      (Real.pi / c) ^ ((d : ℝ) / 2) * r ^ (-(d : ℝ) * (a - 1) / 2) := by
    rw [integral_const_mul, gaussian_spatial_integral hc hr,
      mul_left_comm, ← Real.rpow_add hr]
    congr 2
    ring
  have hpos : 0 < ∫ x, r ^ (-a * d / 2) * Real.exp (-c * ‖x - y‖ ^ 2 / r) := by
    rw [hi]
    positivity
  rw [← hi]
  exact (ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_integral_ne_zero hpos.ne')
    (ae_of_all _ fun x => by dsimp; positivity)).symm

/-- Finiteness of the space-time mass used to integrate the stopped estimate (2.10). -/
theorem gaussian_envelope_finite (hd : 0 < d) (hc : 0 < c) (hS : 0 < S)
    (ha : a < 1 + 2 / (d : ℝ)) (y : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ r in Ioo 0 S, ∫⁻ x, ENNReal.ofReal
      (r ^ (-a * d / 2) * Real.exp (-c * ‖x - y‖ ^ 2 / r))) ≠ ∞ := by
  have hd' : 0 < (d : ℝ) := by positivity
  have hl : -1 < -(d : ℝ) * (a - 1) / 2 := by
    have h : a - 1 < 2 / (d : ℝ) := by linarith
    linarith [(lt_div_iff₀ hd').mp h]
  have hi := ((intervalIntegral.integrableOn_Ioo_rpow_iff hS).mpr hl).const_mul
    ((Real.pi / c) ^ ((d : ℝ) / 2))
  have hnn : ∀ᵐ r ∂volume.restrict (Ioo 0 S),
      0 ≤ (Real.pi / c) ^ ((d : ℝ) / 2) * r ^ (-(d : ℝ) * (a - 1) / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr' := hr.1
    positivity
  have hi' := ofReal_integral_eq_lintegral_ofReal hi hnn
  refine Eq.trans_ne ?_ (hi'.symm.trans_ne ENNReal.ofReal_ne_top)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact gaussian_envelope_mass hc hr.1 a y

variable {p : ℝ}

/-- Exact p-mass of the translated heat kernel. -/
theorem heat_power_mass (hp : 0 < p) (hr : 0 < r) (y : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ x, ENNReal.ofReal (heat d r (x - y)) ^ p) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-p * d / 2) *
        (Real.pi / (p / 2)) ^ ((d : ℝ) / 2) * r ^ (-(d : ℝ) * (p - 1) / 2)) := by
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity),
      ← gaussian_envelope_mass (by positivity : 0 < p / 2) hr p y,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (heat_pos _ hr _).le hp.le]
  unfold heat
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul,
      ← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) hr.le,
      show -(d : ℝ) / 2 * p = -p * d / 2 by ring,
      show -‖x - y‖ ^ 2 / (2 * r) * p = -(p / 2) * ‖x - y‖ ^ 2 / r by ring,
      mul_assoc]

/-- The large-jump intensity bound is integrable in space for kq > d. -/
theorem cutoff_spatial_integrable {k q : ℝ} (hkq : (d : ℝ) < k * q) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) => (1 + ‖y‖) ^ (-(k * q))) volume := by
  apply integrable_one_add_norm
  rwa [finrank_euclideanSpace_fin]

/-- The nonnegative integral used in the estimate for the number of deleted jumps. -/
theorem cutoff_spatial_finite {k q : ℝ} (hq : 0 < q) (hk : (d : ℝ) / q < k) :
    (∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + ‖y‖) ^ (-(k * q)))) ≠ ∞ := by
  apply LT.lt.ne
  apply finite_integral_one_add_norm
  rw [finrank_euclideanSpace_fin]
  exact (div_lt_iff₀ hq).mp hk

end LevySHE
