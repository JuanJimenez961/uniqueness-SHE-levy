module

public import LevyIntegration.Compensation
public import LevySHE.Tail
public import LevyIntegration.LargeMarks
public import LevySHE.Window

@[expose] public section

open LevyIntegration LevyIntegration.Noise

/-!
# No rejected jump before the current time

Checking earlier rational times gives a jointly measurable version of the
event. The exceptional set of outcomes is independent of both the observation
time and the integer cutoff.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace LevySHE.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {H G : Field d Ω} {p q k : ℝ}

/-- The two tests on jumps strictly before time t. -/
def rejected (H G : Field d Ω) (k : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) : Set (ST d × ℝ) :=
  {a | a.1.1 ∈ Ioo 0 t ∧
    ((n : ℝ) < |(H (a.1,ω) - G (a.1,ω)) * a.2| ∨ spatialCutoff n k a.1.2 < ‖a.2‖ₑ)}

private theorem measurable_rejected {ξ : Noise d P} (hH : ξ.Predictable H)
    (hG : ξ.Predictable G) (k : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) :
    MeasurableSet (rejected H G k n ω t) := by
  have hH' : Measurable (fun a : ST d × ℝ => H (a.1,ω)) :=
    hH.measurable.comp (measurable_fst.prodMk measurable_const)
  have hG' : Measurable (fun a : ST d × ℝ => G (a.1,ω)) :=
    hG.measurable.comp (measurable_fst.prodMk measurable_const)
  have hcut : Measurable (fun a : ST d × ℝ => spatialCutoff n k a.1.2) := by
    unfold spatialCutoff
    fun_prop
  exact ((measurableSet_Ioo (a := 0) (b := t)).preimage (measurable_fst.comp measurable_fst)).inter
    ((measurableSet_lt (measurable_const (a := (n : ℝ)))
      (continuous_abs.measurable.comp ((hH'.sub hG').mul measurable_snd))).union
      (measurableSet_lt hcut measurable_snd.eNorm))

private theorem predictable_clock (ξ : Noise d P) :
    Measurable[ξ.F.predictable] (fun z : ℝ≥0 × Ω => z.1) := by
  apply measurable_of_Ioi
  intro t
  have he : (fun z : ℝ≥0 × Ω => z.1) ⁻¹' Ioi t = Ioi t ×ˢ univ := by
    ext z
    simp
  rw [he]
  exact measurableSet_predictable_Ioi_prod MeasurableSet.univ

private theorem marked_rejected {ξ : Noise d P} (hH : ξ.Predictable H)
    (hG : ξ.Predictable G) (k : ℝ) (n : ℕ) (t : ℝ) :
    ξ.MarkedPredictable (fun ω => (rejected H G k n ω t).indicator (fun _ => 1)) := by
  let X := ((ℝ≥0 × Ω) × Space d) × ℝ
  let m := (ξ.F.predictable.prod (borel (Space d))).prod (borel ℝ)
  let A := {z : X | (((z.1.1.1 : ℝ),z.1.2),z.2) ∈ rejected H G k n z.1.1.2 t}
  have htime : Measurable[m] (fun z : X => (z.1.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp ((ξ.predictable_clock.comp measurable_fst).comp measurable_fst)
  have hz : Measurable[m] (fun z : X => z.2) := by
    unfold m
    rw [← BorelSpace.measurable_eq (α := ℝ)]
    exact measurable_snd
  have hy : Measurable[m] (fun z : X => z.1.2) := by
    unfold m
    rw [← BorelSpace.measurable_eq (α := Space d)]
    exact measurable_snd.comp measurable_fst
  have hΔ : Measurable[m] (fun z : X =>
      H (((z.1.1.1 : ℝ),z.1.2),z.1.1.2) - G (((z.1.1.1 : ℝ),z.1.2),z.1.1.2)) :=
    (hH.predictable.sub hG.predictable).comp measurable_fst
  have hcut : Measurable[m] (fun z : X => spatialCutoff n k z.1.2) := by
    have hm : Measurable (fun y : Space d => spatialCutoff n k y) := by
      unfold spatialCutoff
      fun_prop
    exact hm.comp hy
  have hA : MeasurableSet[m] A := ((measurableSet_Ioo (a := 0) (b := t)).preimage htime).inter
    ((measurableSet_lt (measurable_const (a := (n : ℝ)))
      (continuous_abs.measurable.comp (hΔ.mul hz))).union (measurableSet_lt hcut hz.eNorm))
  have he : (fun z : X => (rejected H G k n z.1.1.2 t).indicator (fun _ => (1 : ℝ≥0∞))
      (((z.1.1.1 : ℝ),z.1.2),z.2)) = A.indicator (fun _ => 1) := by
    funext z
    simp only [Set.indicator, A, mem_ofPred_eq]
  unfold MarkedPredictable
  rw [he]
  exact measurable_const.indicator hA

private theorem nullMeasurable_no_rejected {ξ : Noise d P} (hH : ξ.Predictable H)
    (hG : ξ.Predictable G) (k : ℝ) (n : ℕ) (t : ℝ) :
    NullMeasurableSet {ω | ξ.N ω (rejected H G k n ω t) = 0} P := by
  have hm := (marked_rejected hH hG k n t).aemeasurable
  simp_rw [lintegral_indicator_const (measurable_rejected hH hG k n _ t), one_mul] at hm
  exact nullMeasurableSet_eq_fun hm aemeasurable_const

/-- A jointly measurable representative of the event of no rejected jump
strictly before the observation time. -/
noncomputable def safe (ξ : Noise d P) (H G : Field d Ω) (k : ℝ) (n : ℕ) :
    Set (ST d × Ω) :=
  ⋂ r : ℚ, {z | z.1.1 ≤ (r : ℝ)} ∪
    Prod.snd ⁻¹' toMeasurable P {ω | ξ.N ω (rejected H G k n ω r) = 0}

theorem measurable_safe (ξ : Noise d P) (_hH : ξ.Predictable H) (_hG : ξ.Predictable G)
    (k : ℝ) (n : ℕ) : MeasurableSet (ξ.safe H G k n) :=
  MeasurableSet.iInter fun _ =>
    (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).union
      ((measurableSet_toMeasurable _ _).preimage measurable_snd)
omit [MeasurableSpace Ω] in
private theorem rejected_mono (H G : Field d Ω) (k : ℝ) (n : ℕ) (ω : Ω) :
    Monotone (rejected H G k n ω) := by
  intro t s hts a ha
  exact ⟨⟨ha.1.1, ha.1.2.trans_le hts⟩, ha.2⟩

/-- One exceptional set suffices for every time, spatial point and cutoff.
The use of strict inequality at the upper endpoint allows rational times. -/
theorem ae_safe_iff (ξ : Noise d P) (hH : ξ.Predictable H) (hG : ξ.Predictable G)
    (k : ℝ) : ∀ᵐ ω ∂P, ∀ (n : ℕ) (y : ST d),
      (y,ω) ∈ ξ.safe H G k n ↔ ξ.N ω (rejected H G k n ω y.1) = 0 := by
  have h := ae_all_iff.mpr fun n : ℕ => ae_all_iff.mpr fun r : ℚ =>
    (nullMeasurable_no_rejected hH hG k n r).toMeasurable_ae_eq.mem_iff
  filter_upwards [h] with ω hω
  intro n y
  rw [safe, mem_iInter]
  constructor
  · intro hs
    let A := fun r : {r : ℚ // (r : ℝ) < y.1} => rejected H G k n ω r.val
    have hz : ξ.N ω (⋃ r, A r) = 0 := by
      apply measure_iUnion_null
      intro r
      exact (hω n r.val).mp ((hs r.val).resolve_left (not_le.mpr r.property))
    apply measure_mono_null _ hz
    intro a ha
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn ha.1.2
    exact mem_iUnion.mpr ⟨⟨r,hr'⟩,⟨ha.1.1,hr⟩, ha.2⟩
  · intro hz r
    rcases le_total y.1 (r : ℝ) with hle | hge
    · exact Or.inl hle
    · exact Or.inr ((hω n r).mpr (measure_mono_null (rejected_mono H G k n ω hge) hz))

/-- The two transformed jump sums and the spatial tail give a common
cutoff for every time in a given finite interval. -/
theorem ae_no_rejected (ξ : Noise d P) (hc : Chong d ξ.ν ξ.b p q)
    (hk : (d : ℝ) / q < k) (fH : ξ.finiteApproximants H) (fG : ξ.finiteApproximants G)
    (S : ℝ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ξ.N ω (rejected H G k n ω S) = 0 := by
  filter_upwards [ξ.ae_eventually_no_large_marks fH, ξ.ae_eventually_no_large_marks fG,
    ξ.ae_eventually_no_tail hc S hk] with ω hH hG htail
  obtain ⟨l,hl⟩ := eventually_atTop.mp hH
  obtain ⟨m,hm⟩ := eventually_atTop.mp hG
  filter_upwards [eventually_ge_atTop (l+m), htail] with n hn hnt
  refine measure_mono_null ?_ (measure_union_null
    (measure_union_null (hl l le_rfl) (hm m le_rfl)) hnt)
  intro a ha
  rcases ha.2 with h | h
  · left
    by_contra h'
    have h1 : |H (a.1,ω) * a.2| ≤ (l : ℝ) := le_of_not_gt (fun h => h' (Or.inl h))
    have h2 : |G (a.1,ω) * a.2| ≤ (m : ℝ) := le_of_not_gt (fun h => h' (Or.inr h))
    rw [sub_mul] at h
    exact (not_lt_of_ge ((abs_sub _ _).trans ((add_le_add h1 h2).trans
      (by exact_mod_cast hn)))) h
  · exact Or.inr ⟨ha.1,h⟩

theorem cover_safe (ξ : Noise d P) (hc : Chong d ξ.ν ξ.b p q)
    (hk : (d : ℝ) / q < k) (hH : ξ.Predictable H) (hG : ξ.Predictable G)
    (fH : ξ.finiteApproximants H) (fG : ξ.finiteApproximants G) (S : ℝ) :
    ∀ᵐ z ∂(window d S).prod P, ∀ᶠ n : ℕ in atTop, z ∈ ξ.safe H G k n := by
  have ht : ∀ᵐ y ∂window d S, y.1 < S :=
    ae_restrict_mem (measurableSet_lt measurable_fst measurable_const)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_snd.ae (ξ.ae_safe_iff hH hG k),
    Measure.quasiMeasurePreserving_snd.ae (ξ.ae_no_rejected hc hk fH fG S)] with z hz he h
  filter_upwards [h] with n hn
  exact (he n z.1).mpr (measure_mono_null (rejected_mono H G k n z.2 hz.le) hn)

end LevySHE.Noise
