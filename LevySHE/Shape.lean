module

public import LevySHE.Lag
public import LevySHE.Temporal

@[expose] public section

open LevyIntegration

/-!
# Uniform row and column integrals of the Gaussian majorant

The jump estimate uses the power p and β = k(p-q). The drift estimate
uses power one and β = ℓ. Reflecting time in the window exchanges rows
and columns, so the same integral controls both.
-/

open MeasureTheory Set Real
open scoped ENNReal NNReal

namespace LevySHE

/-- A causal Gaussian kernel with an extra singularity of order β/2. -/
noncomputable def shape (d : ℕ) (p β c l : ℝ) (x y : ST d) : ℝ≥0∞ :=
  if y.1 < x.1 then
    ENNReal.ofReal (exp (-p*l*(x.1-y.1)) * (x.1-y.1) ^ (-p*(d:ℝ)/2 - β/2) *
      exp (-c*‖x.2-y.2‖^2 / (x.1-y.1)))
  else 0

theorem measurable_shape (d : ℕ) (p β c l : ℝ) :
    Measurable (Function.uncurry (shape d p β c l)) := by
  unfold Function.uncurry shape
  apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
  · fun_prop
  · exact measurable_const

variable {d : ℕ} {p β c l S : ℝ}

private lemma shape_spatial {r : ℝ} (hr : 0 < r) (hc : 0 < c)
    (y : Space d) :
    (∫⁻ x : Space d, ENNReal.ofReal
      (exp (-p*l*r) * r ^ (-p*(d:ℝ)/2 - β/2) * exp (-c*‖x-y‖^2 / r))) =
      ENNReal.ofReal ((π / c) ^ ((d:ℝ)/2)) *
      ENNReal.ofReal (exp (-p*l*r) * r ^ (-((d:ℝ)*(p-1)/2 + β/2))) := by
  have hi : (∫ x : Space d, exp (-p*l*r) * r ^ (-p*(d:ℝ)/2 - β/2) *
      exp (-c*‖x-y‖^2 / r)) =
      (π / c) ^ ((d:ℝ)/2) * (exp (-p*l*r) * r ^ (-((d:ℝ)*(p-1)/2 + β/2))) := by
    rw [integral_const_mul, gaussian_spatial_integral hc hr, mul_left_comm, mul_assoc,
      ← Real.rpow_add hr]
    congr 3
    ring
  have hpos : 0 < ∫ x : Space d, exp (-p*l*r) * r ^ (-p*(d:ℝ)/2 - β/2) *
      exp (-c*‖x-y‖^2 / r) := by
    rw [hi]
    positivity
  rw [← ENNReal.ofReal_mul (by positivity), ← hi]
  exact (ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero hpos.ne')
    (ae_of_all _ fun x => by dsimp; positivity)).symm

private lemma shape_column_at (hp : 0 < p) (hc : 0 < c) (hl : 0 < l)
    (hz : (d:ℝ)*(p-1)/2 + β/2 < 1) (y : ST d) (hy : 0 ≤ y.1) :
    (∫⁻ x, shape d p β c l x y ∂window d S) ≤
      ENNReal.ofReal ((π / c)^((d:ℝ)/2)) *
      ENNReal.ofReal (∫ r in Ioo (0:ℝ) S, exp (-p*l*r) * r ^ (-((d:ℝ)*(p-1)/2+β/2))) := by
  let F := fun (r : ℝ) (x : Space d) =>
    ENNReal.ofReal (exp (-p*l*r) * r ^ (-p*(d:ℝ)/2 - β/2) * exp (-c*‖x-y.2‖^2 / r))
  have hK : Measurable (fun x => shape d p β c l x y) :=
    (measurable_shape d p β c l).comp (measurable_id.prodMk measurable_const)
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) S)]
      fun r => exp (-p*l*r) * r ^ (-((d:ℝ)*(p-1)/2+β/2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact mul_nonneg (exp_pos _).le (Real.rpow_nonneg hr.1.le _)
  calc
    _ = ∫⁻ r in Ioo 0 (S-y.1), ∫⁻ x, F r x := window_lag_integral S hy F hK
    _ ≤ ∫⁻ r in Ioo 0 S, ∫⁻ x, F r x :=
      lintegral_mono_set (Ioo_subset_Ioo_right (sub_le_self S hy))
    _ = _ := by
      rw [ofReal_integral_eq_lintegral_ofReal (temporal_integrable S hp hl hz) hn,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact shape_spatial hr.1 hc y.2

/-- Column bound for the jump and drift terms. -/
theorem shape_column (hp : 0 < p) (hc : 0 < c) (hl : 0 < l)
    (hz : (d:ℝ)*(p-1)/2 + β/2 < 1) :
    ∀ᵐ y ∂window d S, (∫⁻ x, shape d p β c l x y ∂window d S) ≤
      ENNReal.ofReal ((π / c)^((d:ℝ)/2)) *
      ENNReal.ofReal (∫ r in Ioo (0:ℝ) S, exp (-p*l*r) * r ^ (-((d:ℝ)*(p-1)/2+β/2))) := by
  have hmem : ∀ᵐ y ∂window d S, y.1 ∈ Ioo 0 S := by
    rw [window_eq]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hmem] with y hy
  exact shape_column_at hp hc hl hz y hy.1.le

private lemma reflect_time (S : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioo 0 S, f t) = ∫⁻ r in Ioo 0 S, f (S-r) := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_sub_left_eq_self _ S]
  apply lintegral_congr
  intro r
  have h : S-r ∈ Ioo 0 S ↔ r ∈ Ioo 0 S := by
    simp only [mem_Ioo]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  simp only [Set.indicator, h]

/-- Row bound by reflecting time about the midpoint of (0,S). -/
theorem shape_row (hp : 0 < p) (hc : 0 < c) (hl : 0 < l)
    (hz : (d:ℝ)*(p-1)/2 + β/2 < 1) :
    ∀ᵐ x ∂window d S, (∫⁻ y, shape d p β c l x y ∂window d S) ≤
      ENNReal.ofReal ((π / c)^((d:ℝ)/2)) *
      ENNReal.ofReal (∫ r in Ioo (0:ℝ) S, exp (-p*l*r) * r ^ (-((d:ℝ)*(p-1)/2+β/2))) := by
  have hmem : ∀ᵐ x ∂window d S, x.1 ∈ Ioo 0 S := by
    rw [window_eq]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hmem] with x hx
  let x' : ST d := (S - x.1, x.2)
  have hrow : Measurable (shape d p β c l x) :=
    (measurable_shape d p β c l).comp (measurable_const.prodMk measurable_id)
  have hcol : Measurable (fun y => shape d p β c l y x') :=
    (measurable_shape d p β c l).comp (measurable_id.prodMk measurable_const)
  refine le_trans (le_of_eq ?_) (shape_column_at (S := S) hp hc hl hz x' (sub_nonneg.mpr hx.2.le))
  rw [window_eq, lintegral_prod _ hrow.aemeasurable,
    lintegral_prod _ hcol.aemeasurable, reflect_time]
  apply lintegral_congr
  intro r
  apply lintegral_congr
  intro y
  have h : S-r < x.1 ↔ S-x.1 < r := by constructor <;> intro ht <;> linarith
  simp only [shape, x', h, show x.1 - (S-r) = r - (S-x.1) by ring, norm_sub_rev x.2 y]

end LevySHE
