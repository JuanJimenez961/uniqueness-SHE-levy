module

public import LevySHE.Stable
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

open LevyIntegration

/-!
# Stable moments from the Lévy density

Start with the density x^(-1-α) on the positive half-line. Reflection
gives the negative half-line, with independent weights for the two signs.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
namespace LevySHE

/-- The measure x^(-1-α) dx on x > 0. -/
def stableRadial (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun x : ℝ => ‖x‖ₑ ^ (-1 - α))

/-- Stable Lévy measure (1.6) with weights cPos and cNeg on the two half-lines. -/
def stableLevyMeasure (α : ℝ) (cPos cNeg : ℝ≥0) : Measure ℝ :=
  (cPos : ℝ≥0∞) • stableRadial α + (cNeg : ℝ≥0∞) • (stableRadial α).map Neg.neg

variable {α a q r : ℝ} {cPos cNeg : ℝ≥0}

private theorem stable_radial_integral (α a : ℝ) (cPos cNeg : ℝ≥0)
    {s : Set ℝ} (hs : MeasurableSet s) (hs' : ∀ z, -z ∈ s ↔ z ∈ s) :
    (∫⁻ z in s, ‖z‖ₑ ^ a ∂stableLevyMeasure α cPos cNeg) =
      (↑(cPos + cNeg) : ℝ≥0∞) * ∫⁻ x in s ∩ Ioi 0, ENNReal.ofReal (x ^ (a - α - 1)) := by
  let F := s.indicator (fun z : ℝ => ‖z‖ₑ ^ a)
  have hF : Measurable F := (measurable_id.eNorm.pow_const a).indicator hs
  have he : (fun z : ℝ => F (-z)) = F := by
    ext z
    by_cases hz : z ∈ s
    · simp only [F, indicator_of_mem hz, indicator_of_mem ((hs' z).mpr hz), eNorm_neg]
    · simp only [F, indicator_of_notMem hz, indicator_of_notMem (mt (hs' z).mp hz)]
  rw [← lintegral_indicator hs]
  change (∫⁻ z, F z ∂stableLevyMeasure α cPos cNeg) = _
  rw [stableLevyMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map hF measurable_neg, he, smul_eq_mul, smul_eq_mul, ← add_mul, ENNReal.coe_add]
  congr 1
  unfold stableRadial
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF]
  have hprod : (fun z : ℝ => ‖z‖ₑ ^ (-1 - α)) * F =
      s.indicator (fun z => ‖z‖ₑ ^ (-1 - α) * ‖z‖ₑ ^ a) := by
    ext z
    by_cases hz : z ∈ s <;> simp [F, hz]
  rw [hprod, lintegral_indicator hs, Measure.restrict_restrict hs]
  apply setLIntegral_congr_fun (hs.inter measurableSet_Ioi)
  intro x hx
  have hx' : 0 < x := hx.2
  dsimp only
  rw [Real.eNorm_of_nonneg hx'.le, ← ENNReal.rpow_add _ _
      (ENNReal.ofReal_pos.mpr hx').ne' ENNReal.ofReal_ne_top,
      ENNReal.ofReal_rpow_of_pos hx', show -1 - α + a = a - α - 1 by ring]

/-- Integrate the small marks up to an arbitrary positive radius. -/
theorem stable_below (cPos cNeg : ℝ≥0) (ha : α < a) (hr : 0 < r) :
    (∫⁻ z in {z : ℝ | ‖z‖ₑ ≤ ENNReal.ofReal r}, ‖z‖ₑ ^ a ∂stableLevyMeasure α cPos cNeg) =
      (↑(cPos + cNeg) : ℝ≥0∞) * ENNReal.ofReal (r ^ (a - α) / (a - α)) := by
  have hs : MeasurableSet {z : ℝ | ‖z‖ₑ ≤ ENNReal.ofReal r} :=
    measurableSet_le measurable_id.eNorm measurable_const
  have he : {z : ℝ | ‖z‖ₑ ≤ ENNReal.ofReal r} ∩ Ioi 0 = Ioc 0 r := by
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      have h0 : 0 < z := hz'
      exact ⟨h0, (ENNReal.ofReal_le_ofReal_iff hr.le).mp (by
        rw [← Real.eNorm_of_nonneg h0.le]; exact hz)⟩
    · rintro ⟨hz, hz'⟩
      refine ⟨?_, hz⟩
      change ‖z‖ₑ ≤ ENNReal.ofReal r
      rw [Real.eNorm_of_nonneg hz.le]
      exact ENNReal.ofReal_le_ofReal hz'
  rw [stable_radial_integral α a cPos cNeg hs (by simp), he]
  have hpow : -1 < a - α - 1 := by linarith
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp
    (intervalIntegral.intervalIntegrable_rpow' hpow)
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 r)] fun x : ℝ => x ^ (a - α - 1) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact Real.rpow_nonneg hx.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← intervalIntegral.integral_of_le hr.le, integral_rpow (Or.inl hpow),
    sub_add_cancel, Real.zero_rpow (sub_pos.mpr ha).ne', sub_zero]

/-- Integrate the large marks above an arbitrary positive radius. -/
theorem stable_above (cPos cNeg : ℝ≥0) (hq : q < α) (hr : 0 < r) :
    (∫⁻ z in {z : ℝ | ENNReal.ofReal r < ‖z‖ₑ}, ‖z‖ₑ ^ q ∂stableLevyMeasure α cPos cNeg) =
      (↑(cPos + cNeg) : ℝ≥0∞) * ENNReal.ofReal (r ^ (q - α) / (α - q)) := by
  have hs : MeasurableSet {z : ℝ | ENNReal.ofReal r < ‖z‖ₑ} :=
    measurableSet_lt measurable_const measurable_id.eNorm
  have he : {z : ℝ | ENNReal.ofReal r < ‖z‖ₑ} ∩ Ioi 0 = Ioi r := by
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      have h0 : 0 < z := hz'
      exact (ENNReal.ofReal_lt_ofReal_iff h0).mp (by
        rw [← Real.eNorm_of_nonneg h0.le]; exact hz)
    · intro hz
      have h0 : 0 < z := hr.trans hz
      refine ⟨?_, h0⟩
      change ENNReal.ofReal r < ‖z‖ₑ
      rw [Real.eNorm_of_nonneg h0.le]
      exact (ENNReal.ofReal_lt_ofReal_iff h0).mpr hz
  rw [stable_radial_integral α q cPos cNeg hs (by simp), he]
  have hpow : q - α - 1 < -1 := by linarith
  have hi := integrableOn_Ioi_rpow_of_lt hpow hr
  have hn : 0 ≤ᵐ[volume.restrict (Ioi r)] fun x : ℝ => x ^ (q - α - 1) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact Real.rpow_nonneg (hr.trans hx).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Ioi_rpow_of_lt hpow hr,
    sub_add_cancel, show q - α = -(α - q) by ring, neg_div_neg_eq]

theorem stable_smallMoment (cPos cNeg : ℝ≥0) (ha : α < a) :
    smallMoment (stableLevyMeasure α cPos cNeg) a =
      (↑(cPos + cNeg) : ℝ≥0∞) * ENNReal.ofReal (1 / (a - α)) := by
  simpa only [smallMoment, ENNReal.ofReal_one, Real.one_rpow] using
    stable_below cPos cNeg ha zero_lt_one

theorem stable_largeMoment (cPos cNeg : ℝ≥0) (hq : q < α) :
    largeMoment (stableLevyMeasure α cPos cNeg) q =
      (↑(cPos + cNeg) : ℝ≥0∞) * ENNReal.ofReal (1 / (α - q)) := by
  simpa only [largeMoment, ENNReal.ofReal_one, Real.one_rpow] using
    stable_above cPos cNeg hq zero_lt_one

/-- The two terms in the coefficient come from the regions below and above r. -/
theorem stable_jumpMoment (cPos cNeg : ℝ≥0) (hα : 0 < α) (ha : α < a) (hr : 0 < r) :
    jumpMoment (stableLevyMeasure α cPos cNeg) a (ENNReal.ofReal r) =
      (↑(cPos + cNeg) : ℝ≥0∞) * ENNReal.ofReal (1 / (a - α) + 1 / α) *
        ENNReal.ofReal r ^ (a - α) := by
  let ν := stableLevyMeasure α cPos cNeg
  have hs : MeasurableSet {z : ℝ | ‖z‖ₑ ≤ ENNReal.ofReal r} :=
    measurableSet_le measurable_id.eNorm measurable_const
  have he : {z : ℝ | ‖z‖ₑ ≤ ENNReal.ofReal r}ᶜ = {z : ℝ | ENNReal.ofReal r < ‖z‖ₑ} := by
    ext z
    simp
  have ht : ν {z : ℝ | ENNReal.ofReal r < ‖z‖ₑ} =
      (↑(cPos + cNeg) : ℝ≥0∞) * ENNReal.ofReal (r ^ (-α) / α) := by
    simpa only [ν, ENNReal.rpow_zero, setLIntegral_one, zero_sub, sub_zero] using
      stable_above cPos cNeg hα hr
  have hlow :
      (∫⁻ z in {z : ℝ | ‖z‖ₑ ≤ ENNReal.ofReal r}, (min (ENNReal.ofReal r) ‖z‖ₑ) ^ a ∂ν) =
      (↑(cPos + cNeg) : ℝ≥0∞) * ENNReal.ofReal (r ^ (a - α) / (a - α)) := by
    rw [← stable_below cPos cNeg ha hr]
    apply setLIntegral_congr_fun hs
    intro z hz
    simp only [min_eq_right (show ‖z‖ₑ ≤ ENNReal.ofReal r from hz)]
  have hhigh :
      (∫⁻ z in {z : ℝ | ENNReal.ofReal r < ‖z‖ₑ}, (min (ENNReal.ofReal r) ‖z‖ₑ) ^ a ∂ν) =
      ENNReal.ofReal r ^ a * ((↑(cPos + cNeg) : ℝ≥0∞) * ENNReal.ofReal (r ^ (-α) / α)) := by
    rw [← ht, ← setLIntegral_const]
    apply setLIntegral_congr_fun (he ▸ hs.compl)
    intro z hz
    simp only [min_eq_left (show ENNReal.ofReal r < ‖z‖ₑ from hz).le]
  unfold jumpMoment
  rw [← lintegral_add_compl _ hs, he, hlow, hhigh,
    ENNReal.ofReal_rpow_of_pos hr, ENNReal.ofReal_rpow_of_pos hr]
  have hf : r ^ (a - α) / (a - α) + r ^ a * (r ^ (-α) / α) =
      (1 / (a - α) + 1 / α) * r ^ (a - α) := by
    rw [sub_eq_add_neg a α, Real.rpow_add hr]
    ring
  have h1 : 0 ≤ r ^ (a - α) / (a - α) :=
    div_nonneg (Real.rpow_nonneg hr.le _) (sub_pos.mpr ha).le
  have h2 : 0 ≤ r ^ a * (r ^ (-α) / α) := by positivity
  have h3 : 0 ≤ 1 / (a - α) + 1 / α :=
    add_nonneg (div_nonneg zero_le_one (sub_pos.mpr ha).le) (by positivity)
  rw [mul_assoc (↑(cPos + cNeg) : ℝ≥0∞) (ENNReal.ofReal (1 / (a - α) + 1 / α)),
    ← ENNReal.ofReal_mul h3, ← hf, ENNReal.ofReal_add h1 h2,
    ENNReal.ofReal_mul (Real.rpow_nonneg hr.le a), mul_add]
  ac_rfl

/-- The actual two-sided density satisfies every moment premise of the reduction. -/
theorem stable_moments (hα : 0 < α) (hc : 0 < cPos + cNeg) :
    StableMoments (stableLevyMeasure α cPos cNeg) α := by
  constructor
  · intro p hp _
    rw [stable_smallMoment cPos cNeg hp]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  · intro q _ hq
    rw [stable_largeMoment cPos cNeg hq]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  · intro a ha _
    let C := (↑(cPos + cNeg) : ℝ≥0∞) * ENNReal.ofReal (1 / (a - α) + 1 / α)
    have hC : 0 < C := ENNReal.mul_pos (ENNReal.coe_pos.mpr hc).ne'
      (ENNReal.ofReal_pos.mpr (add_pos (div_pos zero_lt_one (sub_pos.mpr ha)) (by positivity))).ne'
    have hCt : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    refine ⟨C.toNNReal, ENNReal.toNNReal_pos hC.ne' hCt, ?_⟩
    intro R hR hR1
    have hRt := ne_top_of_le_ne_top ENNReal.one_ne_top hR1
    have hr := ENNReal.toReal_pos hR.ne' hRt
    rw [ENNReal.coe_toNNReal hCt]
    simpa only [C, ENNReal.ofReal_toReal hRt] using stable_jumpMoment cPos cNeg hα ha hr

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}

/-- Stable corollary from the general uniqueness assertion and the density itself. -/
theorem UniquenessOn.stable_density (hu : UniquenessOn ξ) (hd : 0 < d)
    (hα : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ)))
    (hc : 0 < cPos + cNeg) (hν : ξ.ν = stableLevyMeasure α cPos cNeg)
    (hb : α < 1 → ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    {T : ℝ} {g : InitialDataOn d T} {σ : ℝ → ℝ} {L : ℝ≥0} (hσ : LipschitzWith L σ)
    {u v : Field d Ω} (h₁ : MildOn ξ g σ u) (h₂ : MildOn ξ g σ v)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : Space d) :
    ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  hu.stable hd hα hsub (hν.symm ▸ stable_moments hα hc) hb hσ h₁ h₂ ht htT x

theorem Uniqueness.stable_density (hu : Uniqueness ξ) (hd : 0 < d)
    (hα : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ)))
    (hc : 0 < cPos + cNeg) (hν : ξ.ν = stableLevyMeasure α cPos cNeg)
    (hb : α < 1 → ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    {g : InitialData d} {σ : ℝ → ℝ} {L : ℝ≥0} (hσ : LipschitzWith L σ)
    {u v : Field d Ω} (h₁ : Mild ξ g σ u) (h₂ : Mild ξ g σ v)
    {t : ℝ} (ht : 0 < t) (x : Space d) :
    ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  hu.stable hd hα hsub (hν.symm ▸ stable_moments hα hc) hb hσ h₁ h₂ ht x

end LevySHE
