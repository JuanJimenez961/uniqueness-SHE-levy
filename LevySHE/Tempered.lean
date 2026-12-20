module

public import LevySHE.Main

@[expose] public section

open LevyIntegration

/-!
# UniquenessOn for truncated and tempered stable noise

An upper stable bound controls both moment ranges. For the comparison of
truncated moments, a lower stable bound in a neighborhood of zero suffices.
For each radius r ≤ 1 we use only marks of size at most r₀ r to estimate the
second moment from below.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
namespace LevySHE

variable {d : ℕ} {μ ν : Measure ℝ} {α a b r₀ : ℝ} {cPos cNeg C D : ℝ≥0}

private theorem integral_domination (h : ν ≤ (C : ℝ≥0∞) • μ)
    (f : ℝ → ℝ≥0∞) :
    (∫⁻ z, f z ∂ν) ≤ C * ∫⁻ z, f z ∂μ := by
  rw [← smul_eq_mul, ← lintegral_smul_measure]
  exact lintegral_mono' h le_rfl

private theorem finite_by_domination (h : ν ≤ (C : ℝ≥0∞) • μ)
    {s : Set ℝ} {f : ℝ → ℝ≥0∞} (hf : (∫⁻ z in s, f z ∂μ) ≠ ∞) :
    (∫⁻ z in s, f z ∂ν) ≠ ∞ := by
  have hs : ν.restrict s ≤ (C : ℝ≥0∞) • μ.restrict s := by
    rw [← Measure.restrict_smul]
    exact Measure.restrict_mono (Subset.refl _) h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hf)
    (integral_domination hs f)

private theorem stable_lower_bound
    (ha : α < 2) (hc : 0 < cPos + cNeg) (h₀ : 0 < r₀) (h₁ : r₀ ≤ 1)
    (hl : (stableLevyMeasure α cPos cNeg).restrict {z : ℝ | ‖z‖ₑ ≤ ENNReal.ofReal r₀} ≤
      (D : ℝ≥0∞) • ν) :
    ∃ B : ℝ≥0, 0 < B ∧ ∀ r : ℝ≥0∞, 0 < r → r ≤ 1 →
      (B : ℝ≥0∞) * r ^ (2 - α) ≤ D * jumpMoment ν 2 r := by
  have hα : 0 < 2 - α := sub_pos.mpr ha
  let m := stableLevyMeasure α cPos cNeg
  let B := ENNReal.ofReal (r₀ ^ (2 - α) / (2 - α))
  have hp : 0 < B := ENNReal.ofReal_pos.mpr (by positivity)
  have hb : B ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨(cPos+cNeg) * B.toNNReal, mul_pos hc (ENNReal.toNNReal_pos hp.ne' hb), ?_⟩
  intro r hr hr1
  have hrt : r ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hr1
  have hx := ENNReal.toReal_pos hr.ne' hrt
  have hx1 : r.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hr1
  let S := {z : ℝ | ‖z‖ₑ ≤ ENNReal.ofReal (r₀ * r.toReal)}
  let T := {z : ℝ | ‖z‖ₑ ≤ ENNReal.ofReal r₀}
  have hST : S ⊆ T := fun _ hz =>
    le_trans hz (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right h₀.le hx1))
  have hSr : ∀ z ∈ S, ‖z‖ₑ ≤ r := by
    intro z hz
    exact le_trans hz ((ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left hx.le h₁)).trans_eq (ENNReal.ofReal_toReal hrt))
  have hS : MeasurableSet S := measurableSet_le measurable_id.eNorm measurable_const
  calc
    _ = ∫⁻ z in S, ‖z‖ₑ ^ (2:ℝ) ∂m := by
      rw [stable_below cPos cNeg ha (mul_pos h₀ hx), ENNReal.coe_mul,
        ENNReal.coe_toNNReal hb, Real.mul_rpow h₀.le hx.le, mul_div_right_comm,
        ENNReal.ofReal_mul (by positivity : 0 ≤ r₀ ^ (2 - α) / (2 - α)),
        ← ENNReal.ofReal_rpow_of_pos hx, ENNReal.ofReal_toReal hrt]
      exact mul_assoc _ _ _
    _ = ∫⁻ z in S, (min r ‖z‖ₑ) ^ (2:ℝ) ∂m := by
      apply setLIntegral_congr_fun hS
      intro z hz
      simp only [min_eq_right (hSr z hz)]
    _ ≤ jumpMoment (m.restrict T) 2 r :=
      lintegral_mono' (Measure.restrict_mono hST le_rfl) le_rfl
    _ ≤ D * jumpMoment ν 2 r := integral_domination hl _

/-- The stable upper bound and the lower bound near zero imply (M)
at every exponent strictly above α and at most two. -/
theorem tempered_comparison (hα : 0 < α) (ha : α < a) (ha₂ : a ≤ 2)
    (hc : 0 < cPos + cNeg) (h₀ : 0 < r₀) (h₁ : r₀ ≤ 1)
    (hu : ν ≤ (C : ℝ≥0∞) • stableLevyMeasure α cPos cNeg)
    (hl : (stableLevyMeasure α cPos cNeg).restrict {z : ℝ | ‖z‖ₑ ≤ ENNReal.ofReal r₀} ≤
      (D : ℝ≥0∞) • ν) :
    ∃ K : ℝ≥0, MomentComparison ν a K := by
  obtain ⟨A,_,hA⟩ := (stable_moments hα hc).power a ha ha₂
  obtain ⟨B,hB,hB'⟩ := stable_lower_bound (ha.trans_le ha₂) hc h₀ h₁ hl
  refine ⟨C * (A / B) * D, ?_⟩
  intro r hr hr1
  have hrt : r ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hr1
  have he : r ^ (a - α) = r ^ (a - 2) * r ^ (2 - α) := by
    rw [← ENNReal.rpow_add _ _ hr.ne' hrt]
    ring_nf
  have hAB : (↑(A / B) : ℝ≥0∞) * ↑B = ↑A := by
    rw [← ENNReal.coe_mul, div_mul_cancel₀ _ hB.ne']
  calc
    _ ≤ C * jumpMoment (stableLevyMeasure α cPos cNeg) a r := integral_domination hu _
    _ = (C * (↑(A / B) : ℝ≥0∞) * r ^ (a - 2)) * (B * r ^ (2 - α)) := by
      rw [hA r hr hr1, he, ← hAB]
      ac_rfl
    _ ≤ (C * (↑(A / B) : ℝ≥0∞) * r ^ (a - 2)) * (D * jumpMoment ν 2 r) :=
      mul_le_mul' le_rfl (hB' r hr hr1)
    _ = _ := by
      rw [ENNReal.coe_mul, ENNReal.coe_mul]
      ac_rfl

/-- The same exponents as in the stable case verify Chong's condition. -/
theorem tempered_chong_comparison
    (hd : 0 < d) (hα : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ)))
    (hc : 0 < cPos + cNeg) (h₀ : 0 < r₀) (h₁ : r₀ ≤ 1)
    (hu : ν ≤ (C : ℝ≥0∞) • stableLevyMeasure α cPos cNeg)
    (hl : (stableLevyMeasure α cPos cNeg).restrict {z : ℝ | ‖z‖ₑ ≤ ENNReal.ofReal r₀} ≤
      (D : ℝ≥0∞) • ν)
    (hb : α < 1 → b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ν) :
    ∃ p q : ℝ, Chong d ν b p q ∧ Comparison d ν p := by
  obtain ⟨p,q,hap,hp2,hpt,_,hq,hqa,hpq⟩ := stable_exponents hα hsub
  have hm := stable_moments hα hc
  have hs : smallMoment ν p ≠ ∞ := finite_by_domination hu (hm.small p hap hp2.le)
  have hL : largeMoment ν q ≠ ∞ := finite_by_domination hu (hm.large q hq hqa)
  exact ⟨p,q,⟨hd,hα.trans hap,hp2.le,hpt,hpq,(hqa.trans hap).le,hs,hL,
    fun hp => hb (hap.trans hp)⟩, fun _ => ⟨p,le_rfl,hpt,
    tempered_comparison hα hap hp2.le hc h₀ h₁ hu hl⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {T : ℝ} {g : InitialDataOn d T} {σ : ℝ → ℝ} {L : ℝ≥0} {u v : Field d Ω}

/-- UniquenessOn for a Lévy measure bounded above by a stable measure and
bounded below by a positive multiple of that measure near the origin. -/
theorem uniqueness_tempered_finite
    (hd : 0 < d) (hα : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ)))
    (hc : 0 < cPos + cNeg) (h₀ : 0 < r₀) (h₁ : r₀ ≤ 1)
    (hupper : ξ.ν ≤ (C : ℝ≥0∞) • stableLevyMeasure α cPos cNeg)
    (hlower : (stableLevyMeasure α cPos cNeg).restrict {z : ℝ | ‖z‖ₑ ≤ ENNReal.ofReal r₀} ≤
      (D : ℝ≥0∞) • ξ.ν)
    (hb : α < 1 → ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    (hσ : LipschitzWith L σ) (hu : MildOn ξ g σ u) (hv : MildOn ξ g σ v) :
    ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) := by
  obtain ⟨p,q,hp,hM⟩ := tempered_chong_comparison hd hα hsub hc h₀ h₁ hupper hlower hb
  exact theorem_1_1_finite hp hM hσ hu hv

/-- Truncation at an arbitrary positive mark size. -/
theorem uniqueness_truncated_stable_finite {R : ℝ}
    (hd : 0 < d) (hα : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ)))
    (hc : 0 < cPos + cNeg) (hR : 0 < R)
    (hν : ξ.ν = (stableLevyMeasure α cPos cNeg).restrict {z : ℝ | ‖z‖ₑ ≤ ENNReal.ofReal R})
    (hb : α < 1 → ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    (hσ : LipschitzWith L σ) (hu : MildOn ξ g σ u) (hv : MildOn ξ g σ v) :
    ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) := by
  refine uniqueness_tempered_finite (C := 1) (D := 1) hd hα hsub hc (lt_min hR zero_lt_one)
    (min_le_right _ _) ?_ ?_ hb hσ hu hv
  · rw [hν, ENNReal.coe_one, one_smul]
    exact Measure.restrict_le_self
  · rw [hν, ENNReal.coe_one, one_smul]
    exact Measure.restrict_mono
      (fun _ hz => le_trans hz (ENNReal.ofReal_le_ofReal (min_le_left _ _))) le_rfl

/-- Exponential tempering multiplies the stable density by exp(-λ|z|). -/
def temperedStableMeasure (α : ℝ) (cPos cNeg : ℝ≥0) (rate : ℝ) : Measure ℝ :=
  (stableLevyMeasure α cPos cNeg).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-rate * |z|)))

theorem temperedStableMeasure_bounds (α : ℝ) (cPos cNeg : ℝ≥0)
    {rate : ℝ} (h : 0 ≤ rate) :
    temperedStableMeasure α cPos cNeg rate ≤ stableLevyMeasure α cPos cNeg ∧
    (stableLevyMeasure α cPos cNeg).restrict {z : ℝ | ‖z‖ₑ ≤ 1} ≤
      ENNReal.ofReal (Real.exp rate) • temperedStableMeasure α cPos cNeg rate := by
  let m := stableLevyMeasure α cPos cNeg
  let S := {z : ℝ | ‖z‖ₑ ≤ 1}
  let f := fun z : ℝ => ENNReal.ofReal (Real.exp (-rate * |z|))
  have hm : Measurable f := by unfold f; fun_prop
  have hS : MeasurableSet S := measurableSet_le measurable_id.eNorm measurable_const
  constructor
  · have hu : m.withDensity f ≤ m.withDensity 1 := by
      apply withDensity_mono
      filter_upwards with z
      exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (abs_nonneg _)))
    rwa [withDensity_one] at hu
  · change m.restrict S ≤ ENNReal.ofReal (Real.exp rate) • m.withDensity f
    have he : m.restrict S = m.withDensity (S.indicator 1) := by
      rw [withDensity_indicator hS, withDensity_one]
    rw [he, ← withDensity_smul _ hm]
    apply withDensity_mono
    filter_upwards with z
    by_cases hz : z ∈ S
    · have hz' : |z| ≤ 1 := by
        change ‖z‖ₑ ≤ 1 at hz
        rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one] at hz
      rw [indicator_of_mem hz, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
      unfold f
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ENNReal.one_le_ofReal,
        Real.one_le_exp_iff, neg_mul, ← sub_eq_add_neg]
      exact sub_nonneg.mpr (mul_le_of_le_one_right h hz')
    · rw [indicator_of_notMem hz]
      exact bot_le

/-- Exponentially tempered stable noise, including unequal sign weights. -/
theorem uniqueness_exponentially_tempered_finite {rate : ℝ}
    (hd : 0 < d) (hα : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ)))
    (hc : 0 < cPos + cNeg) (hr : 0 ≤ rate)
    (hν : ξ.ν = temperedStableMeasure α cPos cNeg rate)
    (hb : α < 1 → ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    (hσ : LipschitzWith L σ) (hu : MildOn ξ g σ u) (hv : MildOn ξ g σ v) :
    ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) := by
  obtain ⟨hup,hlo⟩ := temperedStableMeasure_bounds α cPos cNeg hr
  refine uniqueness_tempered_finite (C := 1) (D := (ENNReal.ofReal (Real.exp rate)).toNNReal)
    hd hα hsub hc zero_lt_one le_rfl ?_ ?_ hb hσ hu hv
  · rwa [hν, ENNReal.coe_one, one_smul]
  · rwa [hν, ENNReal.ofReal_one, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]

variable {g : InitialData d}

theorem uniqueness_tempered
    (hd : 0 < d) (hα : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ)))
    (hc : 0 < cPos + cNeg) (h₀ : 0 < r₀) (h₁ : r₀ ≤ 1)
    (hupper : ξ.ν ≤ (C : ℝ≥0∞) • stableLevyMeasure α cPos cNeg)
    (hlower : (stableLevyMeasure α cPos cNeg).restrict {z : ℝ | ‖z‖ₑ ≤ ENNReal.ofReal r₀} ≤
      (D : ℝ≥0∞) • ξ.ν)
    (hb : α < 1 → ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    (hσ : LipschitzWith L σ) (hu : Mild ξ g σ u) (hv : Mild ξ g σ v) :
    ∀ t : ℝ, 0 < t → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  fun t ht => uniqueness_tempered_finite hd hα hsub hc h₀ h₁ hupper hlower hb hσ
    (hu.through t) (hv.through t) t ht le_rfl

theorem uniqueness_truncated_stable {R : ℝ}
    (hd : 0 < d) (hα : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ)))
    (hc : 0 < cPos + cNeg) (hR : 0 < R)
    (hν : ξ.ν = (stableLevyMeasure α cPos cNeg).restrict {z : ℝ | ‖z‖ₑ ≤ ENNReal.ofReal R})
    (hb : α < 1 → ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    (hσ : LipschitzWith L σ) (hu : Mild ξ g σ u) (hv : Mild ξ g σ v) :
    ∀ t : ℝ, 0 < t → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  fun t ht => uniqueness_truncated_stable_finite hd hα hsub hc hR hν hb hσ
    (hu.through t) (hv.through t) t ht le_rfl

theorem uniqueness_exponentially_tempered {rate : ℝ}
    (hd : 0 < d) (hα : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ)))
    (hc : 0 < cPos + cNeg) (hr : 0 ≤ rate)
    (hν : ξ.ν = temperedStableMeasure α cPos cNeg rate)
    (hb : α < 1 → ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    (hσ : LipschitzWith L σ) (hu : Mild ξ g σ u) (hv : Mild ξ g σ v) :
    ∀ t : ℝ, 0 < t → ∀ x : Space d, ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) :=
  fun t ht => uniqueness_exponentially_tempered_finite hd hα hsub hc hr hν hb hσ
    (hu.through t) (hv.through t) t ht le_rfl

end LevySHE
