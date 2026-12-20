module

public import LevySHE.Integral

@[expose] public section

open LevyIntegration

/-!
# Stable exponents and comparison

This reduction of the stable corollary is conditional on the general
uniqueness theorem. The input for the jump measure consists of the two
moment ranges and the scaling of the truncated moments.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace LevySHE

/-- The moment properties used for stable noise, independent of the choice of drift. -/
structure StableMoments (ν : Measure ℝ) (α : ℝ) : Prop where
  small : ∀ p : ℝ, α < p → p ≤ 2 → smallMoment ν p ≠ ∞
  large : ∀ q : ℝ, 0 < q → q < α → largeMoment ν q ≠ ∞
  power : ∀ a : ℝ, α < a → a ≤ 2 → ∃ C : ℝ≥0, 0 < C ∧
    ∀ r : ℝ≥0∞, 0 < r → r ≤ 1 → jumpMoment ν a r = C * r ^ (a - α)

variable {d : ℕ} {ν : Measure ℝ} {α p b : ℝ}

/-- Choose p above α so that the lower endpoint for q is below α.
When α < 1 the choice also ensures p < 1. -/
theorem stable_exponents (ha : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ))) :
    ∃ p q : ℝ, α < p ∧ p < 2 ∧ p < 1 + 2 / (d : ℝ) ∧
      (α < 1 → p < 1) ∧ 0 < q ∧ q < α ∧ p / (2 + 2 / (d : ℝ) - p) < q := by
  have ht := (lt_min_iff.mp hsub).2
  have ha' : 0 < 1 + α := by linarith
  have hgap : α < α * (2 + 2 / (d : ℝ)) / (1 + α) := by
    rw [lt_div_iff₀ ha']
    exact mul_lt_mul_of_pos_left (by linarith) ha
  have hb : α < (if α < 1 then 1 else (2 : ℝ)) := by
    split
    · assumption
    · exact (lt_min_iff.mp hsub).1
  obtain ⟨p, hap, hp⟩ := exists_between (lt_min hsub (lt_min hgap hb))
  obtain ⟨hp', hp''⟩ := lt_min_iff.mp hp
  obtain ⟨hp2, hpt⟩ := lt_min_iff.mp hp'
  obtain ⟨hg, hb'⟩ := lt_min_iff.mp hp''
  have hden : 0 < 2 + 2 / (d : ℝ) - p := by linarith
  have hlow : p / (2 + 2 / (d : ℝ) - p) < α := by
    rw [div_lt_iff₀ hden]
    rw [lt_div_iff₀ ha'] at hg
    linarith
  obtain ⟨q, hpq, hqa⟩ := exists_between hlow
  refine ⟨p, q, hap, hp2, hpt, ?_, (div_pos (ha.trans hap) hden).trans hpq, hqa, hpq⟩
  intro h
  simpa only [h, ↓reduceIte] using hb'

/-- The comparison constant is the ratio of the two power law coefficients. -/
theorem StableMoments.comparison (hm : StableMoments ν α) (hap : α < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0, MomentComparison ν p C := by
  obtain ⟨A, _, hA⟩ := hm.power p hap hp2
  obtain ⟨B, hB, hB'⟩ := hm.power 2 (hap.trans_le hp2) le_rfl
  refine ⟨A / B, ?_⟩
  intro r hr hr1
  have hrt : r ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hr1
  rw [hA r hr hr1, hB' r hr hr1]
  have he : r ^ (p - α) = r ^ (p - 2) * r ^ (2 - α) := by
    rw [← ENNReal.rpow_add _ _ hr.ne' hrt]
    ring_nf
  have hC : (↑(A / B) : ℝ≥0∞) * ↑B = ↑A := by
    rw [← ENNReal.coe_mul, div_mul_cancel₀ _ hB.ne']
  rw [he, ← hC]
  exact le_of_eq (by ac_rfl)

/-- The stable moment formulas give both sets of assumptions in the general theorem. -/
theorem StableMoments.chong_comparison (hm : StableMoments ν α) (hd : 0 < d)
    (ha : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ)))
    (hb : α < 1 → b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ν) :
    ∃ p q : ℝ, Chong d ν b p q ∧ Comparison d ν p := by
  obtain ⟨p, q, hap, hp2, hpt, _, hq, hqa, hpq⟩ := stable_exponents ha hsub
  exact ⟨p, q, ⟨hd, ha.trans hap, hp2.le, hpt, hpq, (hqa.trans hap).le,
    hm.small p hap hp2.le, hm.large q hq hqa, fun hp => hb (hap.trans hp)⟩,
    fun _ => ⟨p, le_rfl, hpt, hm.comparison hap hp2.le⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}

/-- Conditional stable corollary. The general uniqueness assertion is an explicit premise. -/
theorem UniquenessOn.stable (hu : UniquenessOn ξ) (hd : 0 < d)
    (ha : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ)))
    (hm : StableMoments ξ.ν α)
    (hb : α < 1 → ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    {T : ℝ} {g : InitialDataOn d T} {σ : ℝ → ℝ} {L : ℝ≥0} (hσ : LipschitzWith L σ)
    {u v : Field d Ω} (h₁ : MildOn ξ g σ u) (h₂ : MildOn ξ g σ v)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : Space d) :
    ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) := by
  obtain ⟨p, q, hc, hM⟩ := hm.chong_comparison hd ha hsub hb
  exact hu p q hc hM g σ L hσ u v h₁ h₂ t ht htT x

theorem Uniqueness.stable (hu : Uniqueness ξ) (hd : 0 < d)
    (ha : 0 < α) (hsub : α < min 2 (1 + 2 / (d : ℝ)))
    (hm : StableMoments ξ.ν α)
    (hb : α < 1 → ξ.b = ∫ z in {z : ℝ | ‖z‖ₑ ≤ 1}, z ∂ξ.ν)
    {g : InitialData d} {σ : ℝ → ℝ} {L : ℝ≥0} (hσ : LipschitzWith L σ)
    {u v : Field d Ω} (h₁ : Mild ξ g σ u) (h₂ : Mild ξ g σ v)
    {t : ℝ} (ht : 0 < t) (x : Space d) :
    ∀ᵐ ω ∂P, u ((t,x),ω) = v ((t,x),ω) := by
  obtain ⟨p, q, hc, hM⟩ := hm.chong_comparison hd ha hsub hb
  exact hu p q hc hM g σ L hσ u v h₁ h₂ t ht x

end LevySHE
