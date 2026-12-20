module

public import LevyIntegration.TimeWindow
public import LevySHE.Integral
public import LevySHE.Spatial

@[expose] public section

open LevyIntegration

/-!
# Finite time intervals and weights

The terminal test is at T. The weight has positive variance on the shorter interval (0,S).
The auxiliary Gaussian is the envelope used in the reduction to exponent p.
-/

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace LevySHE

/-- The interval of comparison is strictly inside the interval of observation.
The Gaussian variance has a positive lower bound, which can depend on S and T. -/
structure HeatWindow where
  S : ℝ
  T : ℝ
  R : ℝ
  κ : ℝ
  hS : 0 < S
  hST : S < T
  hRT : R < T
  hκ : 1 < κ
  margin : 0 < R - κ*S

theorem HeatWindow.variance_pos (W : HeatWindow) {t : ℝ} (ht : t ≤ W.S) :
    0 < W.R - W.κ*t :=
  lt_of_lt_of_le W.margin (sub_le_sub_left
    (mul_le_mul_of_nonneg_left ht (zero_lt_one.trans W.hκ).le) W.R)

/-- Leave one third of the gap T-S between R and T and another third
between κS and R. No lower bound on the window length is required. -/
def HeatWindow.interior {S T : ℝ} (hS : 0 < S) (hST : S < T) : HeatWindow where
  S := S
  T := T
  R := S + 2 * ((T-S)/3)
  κ := 1 + ((T-S)/3)/S
  hS := hS
  hST := hST
  hRT := by linarith
  hκ := lt_add_of_pos_right 1 (div_pos (by linarith) hS)
  margin := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hS.ne']
    linarith

def weight (d : ℕ) {Ω : Type*} (W : HeatWindow) (l : ℝ) : Field d Ω :=
  fun z => heatWeight d W.R W.κ l z.1.1 z.1.2

def aux (d : ℕ) {Ω : Type*} (c : ℝ) : Field d Ω :=
  fun z => exp (-c * ‖z.1.2‖^2)

theorem measurable_weight (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (W : HeatWindow) (l : ℝ) :
    Measurable (weight d (Ω := Ω) W l) := by
  unfold weight heatWeight heat
  fun_prop

theorem measurable_aux (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (c : ℝ) :
    Measurable (aux d (Ω := Ω) c) := by
  unfold aux
  fun_prop

theorem weight_ne_zero (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : HeatWindow) (l : ℝ) : ∀ᵐ z ∂(window d W.S).prod P, weight d W l z ≠ 0 := by
  have hm : ∀ᵐ y ∂window d W.S, y.1 < W.S :=
    ae_restrict_mem (measurableSet_lt measurable_fst measurable_const)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm] with z hz
  exact (heatWeight_pos d (W.variance_pos hz.le)
    z.1.2 (l := l)).ne'

theorem aux_ne_zero (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S c : ℝ) : ∀ᵐ z ∂(window d S).prod P, aux d c z ≠ 0 :=
  ae_of_all _ fun _ => Real.exp_ne_zero _

private theorem aux_spatial (d : ℕ) {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    (∫⁻ x : Space d, ‖exp (-c * ‖x‖^2)‖ₑ ^ p) =
      ENNReal.ofReal ((π/(c*p)) ^ ((d : ℝ)/2)) := by
  have h := gaussian_envelope_mass (mul_pos hc hp) zero_lt_one p (0 : Space d)
  simp only [Real.one_rpow, one_mul, sub_zero, div_one, mul_one] at h
  refine Eq.trans ?_ h
  apply lintegral_congr
  intro x
  rw [Real.eNorm_eq_ofReal (exp_pos _).le,
    ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le hp.le, ← Real.exp_mul]
  rw [show -c * ‖x‖^2 * p = -(c*p) * ‖x‖^2 by ring]

theorem aux_mass (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : ℝ) {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    (∫⁻ z, ‖aux d c z‖ₑ ^ p ∂(window d S).prod P) =
      ENNReal.ofReal ((π/(c*p)) ^ ((d : ℝ)/2)) * ENNReal.ofReal S := by
  rw [lintegral_prod _ (((measurable_aux d c).eNorm.pow_const p).aemeasurable)]
  unfold aux
  simp only [lintegral_const, measure_univ, mul_one]
  rw [window_eq, lintegral_prod _ (by fun_prop)]
  simp only [aux_spatial d hc hp, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero]

theorem aux_finite (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : ℝ) {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    (∫⁻ z, ‖aux d c z‖ₑ ^ p ∂(window d S).prod P) ≠ ∞ := by
  rw [aux_mass d P S hc hp]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

end LevySHE
