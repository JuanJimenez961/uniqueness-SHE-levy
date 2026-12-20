module

public import LevySHE.Drift

@[expose] public section

open LevyIntegration

open MeasureTheory
open scoped ENNReal

namespace LevySHE

/-- The drift estimate integrated over the random parameter ω. The kernel
itself is deterministic. The pointwise majorization can be almost sure. -/
theorem drift_field_bound {X Y Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
    {μ : Measure X} {ν : Measure Y} {P : Measure Ω}
    [SFinite μ] [SFinite ν] [SFinite P] {p : ℝ} (hp : 1 ≤ p)
    {K : X → Y → ℝ≥0∞} {f : Y × Ω → ℝ≥0∞} {g : X × Ω → ℝ≥0∞} {A B : ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) (hf : Measurable f) (hg : Measurable g)
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, K x y ∂ν) ≤ A)
    (hcol : ∀ᵐ y ∂ν, (∫⁻ x, K x y ∂μ) ≤ B)
    (hmajor : ∀ᵐ z ∂μ.prod P, g z ≤ ∫⁻ y, K z.1 y * f (y, z.2) ∂ν) :
    (∫⁻ z, g z ^ p ∂μ.prod P) ≤
      A ^ (p - 1) * B * ∫⁻ z, f z ^ p ∂ν.prod P := by
  have hswap : MeasurePreserving Prod.swap (P.prod μ) (μ.prod P) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have hmajor' : ∀ᵐ ω ∂P, ∀ᵐ x ∂μ, g (x,ω) ≤ ∫⁻ y, K x y * f (y,ω) ∂ν :=
    Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hmajor)
  rw [lintegral_prod_symm _ (hg.pow_const p).aemeasurable,
    lintegral_prod_symm _ (hf.pow_const p).aemeasurable]
  have hms : Measurable (fun ω => ∫⁻ y, f (y,ω) ^ p ∂ν) :=
    (hf.pow_const p).lintegral_prod_left'
  rw [← lintegral_const_mul _ hms]
  apply lintegral_mono_ae
  filter_upwards [hmajor'] with ω hω
  have hfω : Measurable (fun y => f (y, ω)) := hf.comp (measurable_id.prodMk measurable_const)
  refine le_trans ?_ (drift_schur_bound hp hK hfω hrow hcol)
  apply lintegral_mono_ae
  filter_upwards [hω] with x hx
  exact ENNReal.rpow_le_rpow hx (zero_le_one.trans hp)

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {μ : Measure X} {P : Measure Ω} [SFinite μ] [SFinite P]
  {p : ℝ} {w F Z V : X × Ω → ℝ} {J K : X → X → ℝ≥0∞} {A B C : ℝ≥0∞}

/-- Integrating the jump moment estimate. This also covers 0 < p < 1,
where the uncompensated Poisson sum is the entire operator. -/
theorem jump_energy_bound (hw : Measurable w) (hF : Measurable F) (hZ : Measurable Z)
    (hJ : Measurable (Function.uncurry J))
    (hcol : ∀ᵐ y ∂μ, (∫⁻ x, J x y ∂μ) ≤ C)
    (hpoint : ∀ᵐ x ∂μ, (∫⁻ ω, ‖w (x,ω) * Z (x,ω)‖ₑ ^ p ∂P) ≤
      ∫⁻ y, J x y * (∫⁻ ω, ‖w (y,ω) * F (y,ω)‖ₑ ^ p ∂P) ∂μ) :
    energy (μ.prod P) w p Z ≤ C * energy (μ.prod P) w p F := by
  have hZp : Measurable (fun x => ‖w x * Z x‖ₑ ^ p) := (hw.mul hZ).eNorm.pow_const p
  have hFp : Measurable (fun x => ‖w x * F x‖ₑ ^ p) := (hw.mul hF).eNorm.pow_const p
  unfold energy
  rw [lintegral_prod _ hZp.aemeasurable, lintegral_prod _ hFp.aemeasurable]
  exact kernel_mass_bound hJ hFp.lintegral_prod_right' hpoint hcol

/-- Integration of the weighted drift bound and addition of the jump part.
For p = 1 the prefactor is one. -/
theorem convolution_energy_bound (hp : 1 ≤ p) (hw : Measurable w) (hF : Measurable F)
    (hZ : Measurable Z) (hV : Measurable V)
    (hJ : Measurable (Function.uncurry J))
    (hcol : ∀ᵐ y ∂μ, (∫⁻ x, J x y ∂μ) ≤ C)
    (hpoint : ∀ᵐ x ∂μ, (∫⁻ ω, ‖w (x,ω) * Z (x,ω)‖ₑ ^ p ∂P) ≤
      ∫⁻ y, J x y * (∫⁻ ω, ‖w (y,ω) * F (y,ω)‖ₑ ^ p ∂P) ∂μ)
    (hK : Measurable (Function.uncurry K))
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, K x y ∂μ) ≤ A)
    (hcolK : ∀ᵐ y ∂μ, (∫⁻ x, K x y ∂μ) ≤ B)
    (hmajor : ∀ᵐ z ∂μ.prod P, ‖w z * V z‖ₑ ≤ ∫⁻ y, K z.1 y * ‖w (y,z.2) * F (y,z.2)‖ₑ ∂μ) :
    energy (μ.prod P) w p (Z + V) ≤
      (2 : ℝ≥0∞) ^ (p - 1) * (C + A ^ (p - 1) * B) * energy (μ.prod P) w p F := by
  have hJump := jump_energy_bound hw hF hZ hJ hcol hpoint
  have hDrift : energy (μ.prod P) w p V ≤ A ^ (p - 1) * B * energy (μ.prod P) w p F :=
    drift_field_bound hp hK (hw.mul hF).eNorm (hw.mul hV).eNorm hrow hcolK hmajor
  have hZp : Measurable (fun x => ‖w x * Z x‖ₑ ^ p) := (hw.mul hZ).eNorm.pow_const p
  have hVp : Measurable (fun x => ‖w x * V x‖ₑ ^ p) := (hw.mul hV).eNorm.pow_const p
  rw [mul_assoc, add_mul]
  refine le_trans ?_ (mul_le_mul' le_rfl (add_le_add hJump hDrift))
  unfold energy
  have hsum : Measurable (fun x => ‖w x * Z x‖ₑ ^ p + ‖w x * V x‖ₑ ^ p) := hZp.add hVp
  rw [← lintegral_add_left hZp, ← lintegral_const_mul _ hsum]
  apply lintegral_mono
  intro z
  dsimp only [Pi.add_apply]
  rw [mul_add]
  exact (ENNReal.rpow_le_rpow (eNorm_add_le _ _) (zero_le_one.trans hp)).trans
    (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)

end LevySHE
