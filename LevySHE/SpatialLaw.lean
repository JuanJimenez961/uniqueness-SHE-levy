module

public import LevyIntegration.Scalar
public import LevySHE.Clock

@[expose] public section

open LevyIntegration

/-!
# From the scalar moment inequality to the spatial jump estimate

At a fixed output point, retain the marks below the spatial cutoff and use
the stopped input. On the active event the only change to the integrand is
the removal of a set of marks of finite intensity.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace LevySHE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p q k S : ℝ} {W : HeatWindow} {n : ℕ} {x : ST d} {ω : Ω}
  {f g Y F H : Field d Ω}

private def spatialR (n : ℕ) (k : ℝ) (x : ST d) (F : Field d Ω) : MarkField d Ω :=
  fun ω a => if ‖a.2‖ₑ ≤ spatialCutoff n k a.1.2 then
    integrand id F x.1 x.2 (a.1,ω) * a.2 else 0

private theorem spatialR_pred (hF : ξ.Predictable F) (n : ℕ) (k : ℝ) (x : ST d) :
    ξ.RealPredictable (spatialR n k x F) := by
  have hi := hF.integrand measurable_id x.1 x.2
  have hm : Measurable (fun y : Space d => spatialCutoff n k y) := by
    unfold spatialCutoff
    fun_prop
  constructor
  · exact Measurable.ite
      (measurableSet_le (measurable_snd.comp measurable_snd).eNorm
        (hm.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))))
      ((hi.measurable.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
        (measurable_snd.comp measurable_snd)) measurable_const
  · let m := (ξ.F.predictable.prod (borel (Space d))).prod (borel ℝ)
    let X := ((ℝ≥0 × Ω) × Space d) × ℝ
    have hz : Measurable[m] (fun a : X => a.2) := by
      unfold m
      rw [← BorelSpace.measurable_eq (α := ℝ)]
      exact measurable_snd
    have hy : Measurable[m] (fun a : X => a.1.2) := by
      unfold m
      rw [← BorelSpace.measurable_eq (α := Space d)]
      exact measurable_snd.comp measurable_fst
    exact Measurable.ite (measurableSet_le hz.eNorm (hm.comp hy))
      ((hi.predictable.comp measurable_fst).mul hz) measurable_const

/-- Keep the two terms in the drift correction together at small marks. -/
private theorem spatial_mark_drift (hc : Chong d ξ.ν ξ.b p q) (h : ℝ)
    {m : ℝ≥0∞} (hm : 1 ≤ m) (hfin : m ≠ ∞) :
    ξ.drift h + (∫ z : ℝ, (if 1 ≤ p then (if ‖z‖ₑ ≤ m then h*z else 0) else 0)
      - χ (h*z) ∂ξ.ν) = if 1 ≤ p then h * cutDrift ξ.ν ξ.b m else 0 := by
  by_cases hp : 1 ≤ p
  · let A := {z : ℝ | 1 < ‖z‖ₑ ∧ ‖z‖ₑ ≤ m}
    have hA : MeasurableSet A :=
      (measurableSet_lt measurable_const measurable_id.eNorm).inter
        (measurableSet_le measurable_id.eNorm measurable_const)
    have hi : Integrable (A.indicator (fun z => h*z)) ξ.ν :=
      (integrable_indicator_iff hA).mpr ((band_integrable hc.hq hfin hc.hl).const_mul h)
    have he : (fun z : ℝ => (if ‖z‖ₑ ≤ m then h*z else 0) - χ (h*z)) =
        fun z => A.indicator (fun z => h*z) z - (χ (h*z) - h * χ z) := by
      funext z
      have hab : |z| ≤ 1 ↔ ‖z‖ₑ ≤ 1 := by
        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_one,
          ENNReal.ofReal_le_ofReal_iff zero_le_one]
      by_cases hz : ‖z‖ₑ ≤ 1
      · have ha : z ∉ A := fun ha => (not_lt_of_ge hz) ha.1
        rw [indicator_of_notMem ha, ite_eq_left (hz.trans hm),
          show χ z = z from ite_eq_left (hab.mpr hz)]
        ring
      · have ha : z ∈ A ↔ ‖z‖ₑ ≤ m := and_iff_right (lt_of_not_ge hz)
        simp [Set.indicator, ha, show χ z = 0 from ite_eq_right (mt hab.mp hz)]
    simp only [ite_eq_left hp, Noise.drift, he, integral_sub hi (ξ.drift_integrable h),
      integral_indicator hA, cutDrift, A]
    rw [integral_const_mul]
    ring
  · have he : (fun z : ℝ => χ (h*z)) =
        {z : ℝ | ‖h*z‖ₑ ≤ 1}.indicator (fun z => h*z) := by
      funext z
      have hab : |h*z| ≤ 1 ↔ ‖h*z‖ₑ ≤ 1 := by
        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_one,
          ENNReal.ofReal_le_ofReal_iff zero_le_one]
      simp only [χ, indicator, mem_ofPred_eq, hab]
    have hA : MeasurableSet {z : ℝ | ‖h*z‖ₑ ≤ 1} :=
      measurableSet_le (measurable_const.mul measurable_id).eNorm measurable_const
    simp only [ite_eq_right hp, zero_sub, integral_neg, he, integral_indicator hA,
      ξ.drift_eq_compensator hc (lt_of_not_ge hp), add_neg_cancel]

private theorem spatial_local_drift (hc : Chong d ξ.ν ξ.b p q)
    (hn : 1 ≤ n) (hk : 0 < k) (hx : x.1 < S)
    (he : ∀ y : ST d, integrand id F x.1 x.2 (y,ω) = H (y,ω)) :
    ξ.localDrift p H (spatialR n k x F) ω =
      if 1 ≤ p then driftField ξ.ν ξ.b n S k F (x,ω) else 0 := by
  have hn' : 1 ≤ (n : ℝ≥0) := by exact_mod_cast hn
  have hh (y : ST d) :
      ξ.drift (H (y,ω)) + (∫ z, ξ.correction p H (spatialR n k x F) ω (y,z) ∂ξ.ν) =
      if 1 ≤ p then integrand id F x.1 x.2 (y,ω) * cutDrift ξ.ν ξ.b (spatialCutoff n k y.2)
      else 0 := by
    simp only [Noise.correction, spatialR, ← he]
    exact spatial_mark_drift hc _ (spatialCutoff_ge_one hn' hk y.2)
      (spatialCutoff_ne_top n hk y.2)
  unfold Noise.localDrift
  simp_rw [hh]
  by_cases hp : 1 ≤ p
  · simp only [ite_eq_left hp, driftField, window]
    rw [← integral_indicator (measurableSet_lt measurable_fst measurable_const)]
    apply integral_congr_ae
    have hpos : ∀ᵐ y ∂base d, 0 < y.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hpos] with y hy
    by_cases ht : y.1 < x.1
    · simp only [integrand, hy, ht, and_self, ↓reduceIte, id_eq, indicator, mem_ofPred_eq,
        ht.trans hx]
      ring
    · simp [integrand, ht, indicator]
  · simp [hp]

private theorem spatial_mark_moment (ν : Measure ℝ) (hp : 0 < p)
    (h : ℝ) (m : ℝ≥0∞) :
    (∫⁻ z : ℝ, ‖if ‖z‖ₑ ≤ m then h*z else 0‖ₑ ^ p ∂ν) = ‖h‖ₑ ^ p * cutMoment ν p m := by
  unfold cutMoment
  have hm : MeasurableSet {z : ℝ | ‖z‖ₑ ≤ m} := measurableSet_le measurable_id.eNorm measurable_const
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top),
    ← lintegral_indicator hm]
  apply lintegral_congr
  intro z
  by_cases hz : ‖z‖ₑ ≤ m
  · simp [indicator, hz, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  · simp [indicator, hz, ENNReal.zero_rpow_of_pos hp]

omit [MeasurableSpace Ω] in
private theorem spatial_ratio (hp : 0 < p) (l : ℝ) (hx : x.1 < W.S)
    {y : ST d} (hy : y.1 ∈ Ioo 0 W.S) (F : Field d Ω) (ω : Ω) :
    ‖heatWeight d W.R W.κ l x.1 x.2‖ₑ ^ p * ‖integrand id F x.1 x.2 (y,ω)‖ₑ ^ p =
      ratio d W l x y ^ p * ‖weight d W l (y,ω) * F (y,ω)‖ₑ ^ p := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  congr 1
  by_cases ht : y.1 < x.1
  · have hwx : 0 < heatWeight d W.R W.κ l x.1 x.2 := heatWeight_pos d (W.variance_pos hx.le) _
    have hwy : 0 < heatWeight d W.R W.κ l y.1 y.2 := heatWeight_pos d (W.variance_pos hy.2.le) _
    have hr := mul_pos (div_pos hwx hwy) (heat_pos d (sub_pos.mpr ht) (x.2-y.2))
    simp only [ratio, integrand, weight, hy.1, ht, and_self, ↓reduceIte, id_eq,
      ← Real.eNorm_eq_ofReal hr.le, ← eNorm_mul]
    congr 1
    field_simp
  · simp [integrand, ratio, ht]

/-- Integrate first over the marks and then over the sample space. -/
private theorem spatial_mass (hp : 0 < p) (hF : ξ.Predictable F)
    (hx : x.1 < W.S) (n : ℕ) (k l : ℝ) (B : ℝ≥0) :
    ‖heatWeight d W.R W.κ l x.1 x.2‖ₑ ^ p *
      ((B : ℝ≥0∞) * ∫⁻ ω, ∫⁻ a, ‖spatialR n k x F ω a‖ₑ ^ p ∂ξ.intensity ∂P) =
    ∫⁻ y, jumpKernel d ξ.ν n W p k B l x y *
      (∫⁻ ω, ‖weight d W l (y,ω) * F (y,ω)‖ₑ ^ p ∂P) ∂window d W.S := by
  let _ := ξ.sigmaFinite
  let _ := ξ.isProbability
  let R := spatialR n k x F
  let M := fun ω y => ∫⁻ z, ‖R ω (y,z)‖ₑ ^ p ∂ξ.ν
  have hR : Measurable (Function.uncurry R) := (spatialR_pred hF n k x).measurable
  have hM : Measurable (Function.uncurry M) := by
    have hm : Measurable (fun w : (Ω × ST d) × ℝ => ‖R w.1.1 (w.1.2,w.2)‖ₑ ^ p) :=
      (hR.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).eNorm.pow_const p
    exact hm.lintegral_prod_right'
  have hprod (ω : Ω) :
      (∫⁻ a, ‖spatialR n k x F ω a‖ₑ ^ p ∂ξ.intensity) = ∫⁻ y, M ω y ∂base d :=
    lintegral_prod _ ((hR.comp measurable_prodMk_left).eNorm.pow_const p).aemeasurable
  have hm (ω : Ω) (y : ST d) :
      M ω y = ‖integrand id F x.1 x.2 (y,ω)‖ₑ ^ p * cutMoment ξ.ν p (spatialCutoff n k y.2) :=
    spatial_mark_moment ξ.ν hp (integrand id F x.1 x.2 (y,ω)) (spatialCutoff n k y.2)
  have hfin : ‖heatWeight d W.R W.κ l x.1 x.2‖ₑ ^ p * (B : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top) ENNReal.coe_ne_top
  have hset : MeasurableSet {y : ST d | y.1 < W.S} := measurableSet_lt measurable_fst measurable_const
  simp_rw [hprod]
  rw [lintegral_lintegral_swap hM.aemeasurable, ← mul_assoc, ← lintegral_const_mul' _ _ hfin,
    window, ← lintegral_indicator hset]
  apply lintegral_congr_ae
  have hpos : ∀ᵐ y ∂base d, 0 < y.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hpos] with y hy
  by_cases hyS : y.1 < W.S
  · have hfm : Measurable (fun ω => ‖weight d W l (y,ω) * F (y,ω)‖ₑ ^ p) :=
      (((measurable_weight d W l).mul hF.measurable).comp measurable_prodMk_left).eNorm.pow_const p
    rw [indicator_of_mem (show y ∈ {y : ST d | y.1 < W.S} from hyS),
      ← lintegral_const_mul' _ _ hfin, ← lintegral_const_mul _ hfm]
    apply lintegral_congr
    intro ω
    rw [hm, jumpKernel, markedKernel, mul_mul_mul_comm, spatial_ratio (W := W) hp l hx ⟨hy,hyS⟩]
    ac_rfl
  · have ht : ¬ y.1 < x.1 := fun h => hyS (h.trans hx)
    simp [indicator, hyS, hm, integrand, ht, ENNReal.zero_rpow_of_pos hp]

private theorem spatial_input_eq {T : ℝ} (ha : ∀ y : ST d, y.1 < x.1 →
    (y,ω) ∈ active ξ T k id f g n) (y : ST d) :
    integrand id ((active ξ T k id f g n).indicator (f-g)) x.1 x.2 (y,ω) =
      (integrand id f x.1 x.2 - integrand id g x.1 x.2) (y,ω) := by
  by_cases ht : 0 < y.1 ∧ y.1 < x.1
  · simp [integrand, ht, indicator_of_mem (ha y ht.2), mul_sub]
  · simp [integrand, ht]

private theorem spatial_agrees (pair : ConvolutionPair ξ W f g Y)
    (hc : Chong d ξ.ν ξ.b p q) (hk : (d:ℝ)/q < k) (hn : 1 ≤ n) (x : ST d) :
    ξ.Agrees (integrand id f x.1 x.2 - integrand id g x.1 x.2)
      (spatialR n k x ((active ξ W.T k id f g n).indicator (f-g))) (event ξ W.T k f g n x) := by
  filter_upwards [pair.event_past k n x] with ω hω
  intro hE
  obtain ⟨ha,hr⟩ := hω hE
  let H := integrand id f x.1 x.2 - integrand id g x.1 x.2
  let R := spatialR n k x ((active ξ W.T k id f g n).indicator (f-g))
  have hsub : {a | R ω a ≠ H (a.1,ω) * a.2} ⊆ tailRegion d x.1 k n := by
    intro a ha'
    change spatialR _ _ _ _ _ _ ≠ _ at ha'
    rw [spatialR, spatial_input_eq ha] at ha'
    have hz : spatialCutoff n k a.1.2 < ‖a.2‖ₑ := lt_of_not_ge fun h => ha' (ite_eq_left h)
    refine ⟨?_,hz⟩
    by_contra ht
    change ¬ (0 < a.1.1 ∧ a.1.1 < x.1) at ht
    exact ha' (by simp [integrand, H, ht])
  constructor
  · rw [ae_iff]
    refine measure_mono_null ?_ hr
    intro a h
    exact ⟨(hsub h).1, Or.inr (hsub h).2⟩
  · exact ne_top_of_le_ne_top (ξ.tail_intensity_finite hc x.1 hk hn) (measure_mono hsub)

private theorem spatial_residual (pair : ConvolutionPair ξ W f g Y)
    (hc : Chong d ξ.ν ξ.b p q) (hk : 0 < k) (hn : 1 ≤ n) (hx : x.1 < W.S)
    {I : Ω → ℝ} (hI : ∀ᵐ ω ∂P, Y (x,ω) = I ω) (l : ℝ) :
    let D := active ξ W.T k id f g n
    let F := D.indicator (f-g)
    let H := integrand id f x.1 x.2 - integrand id g x.1 x.2
    let Z := residual ξ.ν ξ.b n W.S p k D (D.indicator Y) F
    (∫⁻ ω, ‖weight d W l (x,ω) * Z (x,ω)‖ₑ ^ p ∂P) =
    ‖heatWeight d W.R W.κ l x.1 x.2‖ₑ ^ p *
      (∫⁻ ω in event ξ W.T k f g n x, ‖I ω - ξ.localDrift p H (spatialR n k x F) ω‖ₑ ^ p ∂P) := by
  intro D F H Z
  rw [← lintegral_indicator (pair.event_measurable k n x),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hc.hp.le eNorm_ne_top)]
  apply lintegral_congr_ae
  filter_upwards [pair.event_past k n x, hI] with ω hω hi
  by_cases hE : ω ∈ event ξ W.T k f g n x
  · have hD : (x,ω) ∈ D := hE
    have he : ∀ y : ST d, integrand id F x.1 x.2 (y,ω) = H (y,ω) :=
      spatial_input_eq (hω hE).1
    rw [indicator_of_mem hE, spatial_local_drift hc hn hk hx he, eNorm_mul,
      ENNReal.mul_rpow_of_nonneg _ _ hc.hp.le]
    by_cases hp : 1 ≤ p <;> simp [Z, residual, hp, indicator_of_mem hD, hi, weight]
  · have hD : (x,ω) ∉ D := hE
    rw [indicator_of_notMem hE]
    by_cases hp : 1 ≤ p <;>
      simp [Z, residual, hp, indicator_of_notMem hD, ENNReal.zero_rpow_of_pos hc.hp]

/-- Localize the linear difference at each output point. The scalar constant
is independent of the spatial weight and its time damping parameter. -/
theorem truncatedJumpLaw_of_scalar (ξ : Noise d P) (lin : ξ.Linear)
    (mom : ∀ p : ℝ, 0 < p → p ≤ 2 → ξ.LocalMoment p) : TruncatedJumpLaw ξ := by
  intro p q k W hc hk _hz _he f g Y pair n hn D U F hF
  obtain ⟨B,hB⟩ := mom p hc.hp hc.hp2
  refine ⟨B, fun l _hl _hfin => ?_⟩
  have ht : ∀ᵐ x ∂window d W.S, x.1 < W.S :=
    ae_restrict_mem (measurableSet_lt measurable_fst measurable_const)
  filter_upwards [ht, pair.represented] with x hx hrep
  obtain ⟨I,J,hi,hj,hy⟩ := hrep
  have h₁ := pair.first.integrand measurable_id x.1 x.2
  have h₂ := pair.second.integrand measurable_id x.1 x.2
  have h := hB (h₁.sub h₂) (lin h₁ h₂ hi hj) (spatialR_pred hF n k x)
    (pair.event_measurable k n x) (spatial_agrees pair hc hk hn x)
  have hk' : 0 < k := (div_nonneg (Nat.cast_nonneg _) hc.hq.le).trans_lt hk
  exact (spatial_residual pair hc hk' hn hx (I := I-J) hy l).trans_le
    ((mul_le_mul' le_rfl h).trans_eq (spatial_mass (W := W) hc.hp hF hx n k l B))

end LevySHE
