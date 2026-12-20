module

public import LevySHE.Core
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

open LevyIntegration

/-!
The drift estimate leading to (2.14). The kernel can contain
the absolute drift coefficient as well as the ratio of heat weights.
-/

open MeasureTheory
open scoped ENNReal

namespace LevySHE

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

/-- Hölder with the measure of density k. The endpoint p = 1 is exact. -/
theorem weighted_row_power {p : ℝ} (hp : 1 ≤ p)
    {k f : Y → ℝ≥0∞} (hk : Measurable k) (hf : Measurable f) :
    (∫⁻ y, k y * f y ∂ν) ^ p ≤
      (∫⁻ y, k y ∂ν) ^ (p - 1) * ∫⁻ y, k y * f y ^ p ∂ν := by
  rcases hp.eq_or_lt with he | h
  · subst p
    simp
  have hq := Real.HolderConjugate.conjExponent h
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.withDensity k)
    hq.symm (f := fun _ => 1) aemeasurable_const hf.aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow] at hhold
  rw [lintegral_withDensity_eq_lintegral_mul ν hk hf,
    lintegral_withDensity_eq_lintegral_mul ν hk (measurable_const (a := (1 : ℝ≥0∞))),
    lintegral_withDensity_eq_lintegral_mul ν hk (hf.pow_const p)] at hhold
  simp only [Pi.mul_apply, mul_one] at hhold
  have hp0 := zero_lt_one.trans h
  have hpow := ENNReal.rpow_le_rpow hhold hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    one_div, inv_mul_eq_div, hq.div_conj_eq_sub_one] at hpow
  exact hpow

/-- A nonnegative kernel with row mass at most A and column mass at most B
maps p-th powers to an integral at most A^(p-1) B times the input mass.
The estimates only have to hold almost everywhere. -/
theorem drift_schur_bound [SFinite μ] [SFinite ν] {p : ℝ} (hp : 1 ≤ p)
    {K : X → Y → ℝ≥0∞} {f : Y → ℝ≥0∞} {A B : ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) (hf : Measurable f)
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, K x y ∂ν) ≤ A)
    (hcol : ∀ᵐ y ∂ν, (∫⁻ x, K x y ∂μ) ≤ B) :
    (∫⁻ x, (∫⁻ y, K x y * f y ∂ν) ^ p ∂μ) ≤
      A ^ (p - 1) * B * ∫⁻ y, f y ^ p ∂ν := by
  have hprod : Measurable (Function.uncurry fun x y => K x y * f y ^ p) :=
    hK.mul ((hf.pow_const p).comp measurable_snd)
  have hmass := LevySHE.kernel_mass_bound
    (g := fun x => ∫⁻ y, K x y * f y ^ p ∂ν) hK (hf.pow_const p)
    (ae_of_all _ fun _ => le_rfl) hcol
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul' le_rfl hmass)
  rw [← lintegral_const_mul _ hprod.lintegral_prod_right]
  apply lintegral_mono_ae
  filter_upwards [hrow] with x hx
  have hk : Measurable (K x) := hK.comp (measurable_const.prodMk measurable_id)
  exact (weighted_row_power hp hk hf).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hx (sub_nonneg.mpr hp)) le_rfl)

end LevySHE
