module

public import LevySHE.Noise
public import LevySHE.Comparison
public import LevySHE.Spatial

@[expose] public section

open LevyIntegration LevyIntegration.Noise

/-!
# Removing the spatial cutoff for general Lévy noise

The discarded region has finite intensity for each positive integer cutoff.
The regions shrink to the empty set. The probability of seeing no discarded
point tends to one by the Poisson law at zero. Monotonicity gives the
almost sure assertion on each fixed time interval.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LevySHE

/-- Points with time in (0,S) removed by the spatial cutoff M(1+‖y‖)^k. -/
def tailRegion (d : ℕ) (S k : ℝ) (M : ℕ) : Set (ST d × ℝ) :=
  {z | z.1.1 ∈ Ioo 0 S ∧ spatialCutoff M k z.1.2 < ‖z.2‖ₑ}

variable {d : ℕ} {S k p q : ℝ} {M : ℕ} {Ω : Type*}
  [MeasurableSpace Ω] {P : Measure Ω}

theorem measurableSet_tailRegion (d : ℕ) (S k : ℝ) (M : ℕ) :
    MeasurableSet (tailRegion d S k M) := by
  exact (measurableSet_Ioo.preimage (measurable_fst.comp measurable_fst)).inter
    (measurableSet_lt (by unfold spatialCutoff; fun_prop) measurable_snd.eNorm)

theorem tailRegion_antitone (d : ℕ) (S k : ℝ) : Antitone (tailRegion d S k) := by
  intro m n hmn z hz
  refine ⟨hz.1, lt_of_le_of_lt ?_ hz.2⟩
  exact mul_le_mul' (ENNReal.coe_le_coe.mpr (Nat.cast_le.mpr hmn)) le_rfl

theorem iInter_tailRegion_eq_empty (d : ℕ) (S : ℝ) (hk : 0 < k) :
    (⋂ M, tailRegion d S k M) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro z hz
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (eNorm_ne_top (x := z.2))
  have hcut : (m : ℝ≥0∞) ≤ spatialCutoff m k z.1.2 := by
    unfold spatialCutoff
    rw [ENNReal.coe_natCast]
    exact le_mul_of_one_le_right' (ENNReal.one_le_rpow le_self_add hk)
  exact (not_lt_of_ge (hm.le.trans hcut)) (mem_iInter.mp hz m).2

namespace Noise

/-- The estimate for the mean number of removed jumps before S. -/
theorem tail_intensity_le (ξ : Noise d P) (S : ℝ) (hq : 0 < q)
    (hk : 0 < k) (hM : 1 ≤ M) :
    ξ.intensity (tailRegion d S k M) ≤
      ENNReal.ofReal S * ((M : ℝ≥0∞) ^ (-q) * largeMoment ξ.ν q) *
      ∫⁻ y : Space d, ENNReal.ofReal ((1 + ‖y‖) ^ (-(k * q))) := by
  let _ := ξ.sigmaFinite
  let B := tailRegion d S k M
  have hB : MeasurableSet B := measurableSet_tailRegion d S k M
  let F := fun y : Space d => ENNReal.ofReal ((1 + ‖y‖) ^ (-(k * q)))
  let C := (M : ℝ≥0∞) ^ (-q) * largeMoment ξ.ν q
  have hF : Measurable F := by unfold F; fun_prop
  have hM' : 1 ≤ (M : ℝ≥0) := by exact_mod_cast hM
  have he : (volume.restrict (Ioi (0 : ℝ))) (Ioo 0 S) = ENNReal.ofReal S := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left
      (show Ioo (0 : ℝ) S ⊆ Ioi 0 from fun _ h => h.1), Real.volume_Ioo, sub_zero]
  unfold intensity base
  rw [Measure.prod_apply hB, lintegral_prod _
    (measurable_measure_prodMk_left hB).aemeasurable]
  calc
    _ ≤ ∫⁻ t, (Ioo (0 : ℝ) S).indicator (fun _ => ∫⁻ y, C * F y) t
        ∂volume.restrict (Ioi 0) := by
      apply lintegral_mono
      intro t
      by_cases ht : t ∈ Ioo 0 S
      · rw [indicator_of_mem ht]
        apply lintegral_mono
        intro y
        have hz : Prod.mk (t,y) ⁻¹' B = {z : ℝ | spatialCutoff M k y < ‖z‖ₑ} := by
          ext z
          simp only [B, tailRegion, mem_preimage, mem_ofPred_eq, ht, true_and]
        dsimp only
        rw [hz]
        refine (spatial_tail_le ξ.ν hq hM' hk y).trans_eq ?_
        unfold C F
        rw [ENNReal.coe_natCast, ← ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 1 + ‖y‖),
          ENNReal.ofReal_add zero_le_one (norm_nonneg _), ENNReal.ofReal_one,
          ofReal_norm]
        ac_rfl
      · rw [indicator_of_notMem ht]
        have hz : ∀ y : Space d, Prod.mk (t,y) ⁻¹' B = ∅ := by
          intro y
          ext z
          simp only [B, tailRegion, mem_preimage, mem_ofPred_eq, ht, false_and, notMem_empty]
        simp [hz]
    _ = _ := by
      rw [lintegral_indicator_const measurableSet_Ioo, he, lintegral_const_mul C hF]
      unfold C F
      ac_rfl

theorem tail_intensity_finite (ξ : Noise d P) (hc : Chong d ξ.ν ξ.b p q)
    (S : ℝ) (hk : (d : ℝ) / q < k) (hM : 1 ≤ M) :
    ξ.intensity (tailRegion d S k M) ≠ ∞ := by
  have hk' : 0 < k := (div_nonneg (Nat.cast_nonneg _) hc.hq.le).trans_lt hk
  have hm : 1 ≤ (M : ℝ≥0∞) := by exact_mod_cast hM
  have hm' : (M : ℝ≥0∞) ^ (-q) ≠ ∞ := by
    rw [ENNReal.rpow_neg, ENNReal.inv_ne_top]
    exact (zero_lt_one.trans_le (ENNReal.one_le_rpow hm hc.hq)).ne'
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hm' hc.hl)) (cutoff_spatial_finite hc.hq hk))
    (ξ.tail_intensity_le S hc.hq hk' hM)

theorem tail_intensity_tendsto_zero (ξ : Noise d P) (hc : Chong d ξ.ν ξ.b p q)
    (S : ℝ) (hk : (d : ℝ) / q < k) :
    Tendsto (fun M => ξ.intensity (tailRegion d S k M)) atTop (𝓝 0) := by
  have hk' : 0 < k := (div_nonneg (Nat.cast_nonneg _) hc.hq.le).trans_lt hk
  have ht := tendsto_measure_iInter_atTop (μ := ξ.intensity)
    (fun M => (measurableSet_tailRegion d S k M).nullMeasurableSet)
    (tailRegion_antitone d S k) ⟨1, ξ.tail_intensity_finite hc S hk le_rfl⟩
  rwa [iInter_tailRegion_eq_empty d S hk', measure_empty] at ht

/-- The intensity is also the expected number of removed jumps. -/
theorem tail_mean_count (ξ : Noise d P) (hc : Chong d ξ.ν ξ.b p q) (S : ℝ)
    (hk : (d : ℝ) / q < k) (hM : 1 ≤ M) :
    (∫⁻ ω, ξ.N ω (tailRegion d S k M) ∂P) = ξ.intensity (tailRegion d S k M) := by
  let _ := ξ.isProbability
  simpa using ξ.mean_count 0 MeasurableSet.univ (measurableSet_tailRegion d S k M)
    (fun _ hz => hz.1.1) (ξ.tail_intensity_finite hc S hk hM)

/-- For any positive-integer cutoff, the probability of no discarded
point is the exponential of minus the discarded intensity. -/
theorem no_tail_prob (ξ : Noise d P) (hc : Chong d ξ.ν ξ.b p q) (S : ℝ)
    (hk : (d : ℝ) / q < k) (hM : 1 ≤ M) :
    P {ω | ξ.N ω (tailRegion d S k M) = 0} =
      ENNReal.ofReal (Real.exp (-(ξ.intensity (tailRegion d S k M)).toReal)) := by
  let _ := ξ.isProbability
  have hprob := ξ.count_law 0 MeasurableSet.univ (measurableSet_tailRegion d S k M)
    (fun _ hz => hz.1.1) (ξ.tail_intensity_finite hc S hk hM) 0
  have hcast : ∀ a : ℝ≥0∞, (a.toNNReal : ℝ) = a.toReal := fun _ => rfl
  simpa [poissonMeasure_singleton, hcast] using hprob

theorem no_tail_prob_tendsto_one (ξ : Noise d P) (hc : Chong d ξ.ν ξ.b p q)
    (S : ℝ) (hk : (d : ℝ) / q < k) :
    Tendsto (fun M => P {ω | ξ.N ω (tailRegion d S k M) = 0}) atTop (𝓝 1) := by
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ξ.tail_intensity_tendsto_zero hc S hk)
  have ht' := ENNReal.tendsto_ofReal ht.neg.rexp
  simp only [ENNReal.toReal_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one] at ht'
  apply ht'.congr'
  filter_upwards [eventually_ge_atTop 1] with M hM
  exact (ξ.no_tail_prob hc S hk hM).symm

/-- On each fixed interval the noise eventually agrees with its spatial
truncation. This uses the actual count law of the given Poisson measure. -/
theorem ae_eventually_no_tail (ξ : Noise d P) (hc : Chong d ξ.ν ξ.b p q)
    (S : ℝ) (hk : (d : ℝ) / q < k) :
    ∀ᵐ ω ∂P, ∀ᶠ M : ℕ in atTop, ξ.N ω (tailRegion d S k M) = 0 := by
  let _ := ξ.isProbability
  let A := fun M => {ω | ξ.N ω (tailRegion d S k M) = 0}
  have hA : ∀ M, MeasurableSet (A M) := by
    intro M
    exact measurableSet_eq_fun
      ((Measure.measurable_coe (measurableSet_tailRegion d S k M)).comp ξ.measurable)
      measurable_const
  have hmono : Monotone A := by
    intro M M' hMM' ω hω
    exact measure_mono_null (tailRegion_antitone d S k hMM') hω
  have hp : P (⋃ M, A M) = 1 := tendsto_nhds_unique
    (tendsto_measure_iUnion_atTop hmono) (ξ.no_tail_prob_tendsto_one hc S hk)
  have he := (ae_iff_prob_eq_one (MeasurableSet.iUnion hA).mem).mpr hp
  filter_upwards [he] with ω hω
  obtain ⟨M, hM⟩ := mem_iUnion.mp hω
  filter_upwards [eventually_ge_atTop M] with M' hM'
  exact hmono hM' hM

/-- A single probability-one event works for every finite horizon.
The threshold beyond which no points are removed can depend on the horizon. -/
theorem ae_eventually_no_tail_all_times (ξ : Noise d P) (hc : Chong d ξ.ν ξ.b p q)
    (hk : (d : ℝ) / q < k) :
    ∀ᵐ ω ∂P, ∀ S : ℝ, ∀ᶠ M : ℕ in atTop, ξ.N ω (tailRegion d S k M) = 0 := by
  have h := ae_all_iff.mpr (fun n : ℕ => ξ.ae_eventually_no_tail hc (n : ℝ) hk)
  filter_upwards [h] with ω hω
  intro S
  obtain ⟨n, hn⟩ := exists_nat_gt S
  filter_upwards [hω n] with M hM
  apply measure_mono_null _ hM
  intro z hz
  exact ⟨⟨hz.1.1, hz.1.2.trans hn⟩, hz.2⟩

end Noise
end LevySHE
