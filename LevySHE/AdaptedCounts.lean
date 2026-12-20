module

public import LevyIntegration.AdaptedCounts
public import LevySHE.Safe

@[expose] public section

open LevyIntegration LevyIntegration.Noise

/-!
# Predictability of the event of no rejected jump

A count on a finite window ending by t is measurable at t. For predictable
sets this follows from the deterministic count property on rectangles.
We then exhaust the interval by finite windows and use rational times to
obtain a predictable indicator of the event before the current time.
-/

open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal NNReal

namespace LevySHE.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {H G : Field d Ω}

private theorem measurable_mark (ξ : Noise d P) :
    Measurable[generateFrom ξ.rectangles] (fun q : Ω × (ST d × ℝ) => q.2.2) := by
  intro B hB
  apply measurableSet_generateFrom
  refine ⟨0,univ,{z | z.2 ∈ B},MeasurableSet.univ,hB.preimage measurable_snd,
    fun _ _ h => h,?_⟩
  ext q
  exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩

/-- The number of rejected jumps strictly before time t is known at t. -/
theorem adapted_rejected (ξ : Noise d P) (hH : ξ.Predictable H) (hG : ξ.Predictable G)
    (k : ℝ) (n : ℕ) (t : ℝ) :
    Measurable[ξ.F t.toNNReal] (fun ω => ξ.N ω (rejected H G k n ω t)) := by
  let W := {a : ST d × ℝ | a.1.1 ∈ Ioo 0 t}
  have hW : MeasurableSet W := measurableSet_Ioo.preimage (measurable_fst.comp measurable_fst)
  let x := fun q : Ω × (ST d × ℝ) => (((q.2.1.1.toNNReal : ℝ),q.2.1.2),q.1)
  let D := fun q => H (x q) - G (x q)
  let E := {q : Ω × (ST d × ℝ) |
    (n : ℝ) < |D q * q.2.2| ∨ spatialCutoff n k q.2.1.2 < ‖q.2.2‖ₑ}
  have hD : Measurable[generateFrom ξ.rectangles] D :=
    (hH.predictable.sub hG.predictable).comp (ξ.time_measurable.prodMk ξ.spatial_measurable)
  have hcut : Measurable[generateFrom ξ.rectangles]
      (fun q : Ω × (ST d × ℝ) => spatialCutoff n k q.2.1.2) := by
    have hm : Measurable (fun y : Space d => spatialCutoff n k y) := by
      unfold spatialCutoff
      fun_prop
    have hy := ξ.spatial_measurable
    rw [← BorelSpace.measurable_eq] at hy
    exact hm.comp hy
  have hE : MeasurableSet[generateFrom ξ.rectangles] E := by
    let _ : MeasurableSpace (Ω × (ST d × ℝ)) := generateFrom ξ.rectangles
    exact (measurableSet_lt (measurable_const (a := (n : ℝ)))
      (continuous_abs.measurable.comp (hD.mul ξ.measurable_mark))).union
        (measurableSet_lt hcut ξ.measurable_mark.eNorm)
  have he : (fun ω => ξ.N ω (rejected H G k n ω t)) = ξ.countIn W E := by
    funext ω
    rw [countIn,Measure.restrict_apply' hW]
    congr 1
    ext a
    by_cases ha : a.1.1 ∈ Ioo 0 t
    · simp only [rejected, mem_ofPred_eq, ha, true_and, mem_inter_iff, W, and_true,
        mem_preimage, E, D, x, Real.coe_toNNReal _ ha.1.le, Prod.mk.eta]
    · simp only [rejected, W, mem_ofPred_eq, mem_inter_iff, ha, false_and, and_false]
  rw [he]
  exact ξ.adapted_countIn _ hW (fun _ hz => hz.1)
    (fun _ hz => hz.2.le.trans (Real.le_coe_toNNReal t)) hE
private theorem predictable_before (ξ : Noise d P) (hH : ξ.Predictable H)
    (hG : ξ.Predictable G) (k : ℝ) (n : ℕ) (r : ℝ) :
    MeasurableSet[ξ.F.predictable] {z : ℝ≥0 × Ω | (z.1 : ℝ) ≤ r ∨
      z.2 ∈ toMeasurable P {ω | ξ.N ω (rejected H G k n ω r) = 0}} := by
  let _ := ξ.complete
  let A := {ω | ξ.N ω (rejected H G k n ω r) = 0}
  have hA : MeasurableSet[ξ.F r.toNNReal] A :=
    measurableSet_eq_fun (ξ.adapted_rejected hH hG k n r) measurable_const
  have hB : MeasurableSet[ξ.F r.toNNReal] (toMeasurable P A) :=
    Filtration.IsComplete.measurableSet_of_ae_eq hA
      ((ξ.F.le _ _ hA).nullMeasurableSet.toMeasurable_ae_eq)
  by_cases hr : 0 ≤ r
  · have he : {z : ℝ≥0 × Ω | (z.1 : ℝ) ≤ r ∨ z.2 ∈ toMeasurable P A} =
        (Ioi r.toNNReal ×ˢ (toMeasurable P A)ᶜ)ᶜ := by
      ext z
      rw [mem_ofPred_eq, mem_compl_iff, mem_prod, mem_Ioi, mem_compl_iff]
      have h : r.toNNReal < z.1 ↔ r < (z.1 : ℝ) := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr]
      rw [h, ← not_lt]
      tauto
    rw [he]
    exact (measurableSet_predictable_Ioi_prod hB.compl).compl
  · have he : A = univ := by
      apply Set.eq_univ_of_forall
      intro ω
      have hempty : rejected H G k n ω r = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro z hz
        exact hr (hz.1.1.trans hz.1.2).le
      change ξ.N ω (rejected H G k n ω r) = 0
      rw [hempty, measure_empty]
    have hfull : toMeasurable P A = univ :=
      eq_univ_of_univ_subset (he ▸ subset_toMeasurable P A)
    change MeasurableSet[ξ.F.predictable]
      {z : ℝ≥0 × Ω | (z.1 : ℝ) ≤ r ∨ z.2 ∈ toMeasurable P A}
    simp [hfull]

/-- The event of no rejected jump strictly before the observation time
belongs to the predictable σ-algebra times the spatial Borel σ-algebra. -/
theorem predictableSet_safe (ξ : Noise d P) (hH : ξ.Predictable H) (hG : ξ.Predictable G)
    (k : ℝ) (n : ℕ) :
    MeasurableSet[ξ.F.predictable.prod (borel (Space d))]
      ((fun z : (ℝ≥0 × Ω) × Space d => (((z.1.1 : ℝ),z.2),z.1.2)) ⁻¹' ξ.safe H G k n) := by
  rw [safe,Set.preimage_iInter]
  apply MeasurableSet.iInter
  intro r
  exact (ξ.predictable_before hH hG k n r).preimage measurable_fst

/-- The time cutoff preserves predictability when applied to an integrand. -/
theorem predictable_safe_indicator (ξ : Noise d P) (hH : ξ.Predictable H)
    (hG : ξ.Predictable G) (k : ℝ) (n : ℕ) {u : Field d Ω} (hu : ξ.Predictable u) :
    ξ.Predictable ((ξ.safe H G k n).indicator u) := by
  refine ⟨hu.measurable.indicator (ξ.measurable_safe hH hG k n), ?_⟩
  simp only [← Set.indicator_comp_right]
  exact hu.predictable.indicator (ξ.predictableSet_safe hH hG k n)

/-- The indicator of the event of no rejected jump strictly before the
current time is predictable. -/
theorem predictable_safe (ξ : Noise d P) (hH : ξ.Predictable H) (hG : ξ.Predictable G)
    (k : ℝ) (n : ℕ) :
    ξ.Predictable ((ξ.safe H G k n).indicator (fun _ => 1)) :=
  ξ.predictable_safe_indicator hH hG k n ⟨measurable_const, measurable_const⟩

end LevySHE.Noise
