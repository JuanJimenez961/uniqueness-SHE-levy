module

public import LevySHE.Localization
public import LevyIntegration.Scalar

@[expose] public section

open LevyIntegration LevyIntegration.Noise

/-!
# Drift after stopping the terminal heat test

The cutoff acts on the terminal test before multiplication by the ratio
of heat kernels. The correction to the drift therefore scales by this
same ratio. For exponents below one the drift cancels completely.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Classical

noncomputable section

namespace LevySHE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : HeatWindow} {p q a : ℝ} {n : ℕ}

/-- Retain the original integrand while the terminal test remains below
the integrated and individual jump cutoffs. -/
def terminalR (ξ : Noise d P) (H G : Field d Ω) (n : ℕ) : MarkField d Ω :=
  fun ω m => if (m.1,ω) ∈ beforeLevel (ξ.characteristic ∘ G) n ∧
    ‖G (m.1,ω)*m.2‖ₑ ≤ (n:ℝ≥0∞) then H (m.1,ω)*m.2 else 0

private theorem χ_by_eNorm (u : ℝ) : χ u = if ‖u‖ₑ ≤ 1 then u else 0 := by
  have h : |u| ≤ 1 ↔ ‖u‖ₑ ≤ 1 := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one]
  simp only [χ, h]

namespace Noise

/-- Scaling a terminal integrand commutes with its stopped drift provided
the cutoff is applied to the unscaled jump. -/
theorem drift_after_scaling_cutoff (ξ : Noise d P) (r h : ℝ)
    {m : ℝ≥0∞} (hm : 1 ≤ m) (hfin : m ≠ ∞) :
    ξ.drift (r*h) + (∫ z, (if ‖h*z‖ₑ ≤ m then (r*h)*z else 0) - χ ((r*h)*z) ∂ξ.ν) =
      r * ξ.stoppedDrift h m := by
  let A := {z : ℝ | 1 < ‖h*z‖ₑ ∧ ‖h*z‖ₑ ≤ m}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const (measurable_const.mul measurable_id).eNorm).inter
      (measurableSet_le (measurable_const.mul measurable_id).eNorm measurable_const)
  have hi : Integrable (A.indicator (fun z => h*z)) ξ.ν :=
    (integrable_indicator_iff hA).mpr (ξ.scaled_band_integrable h hfin)
  have he :
      (fun z => (if ‖h*z‖ₑ ≤ m then (r*h)*z else 0) - χ ((r*h)*z)) =
      (fun z => r * ((χ (h*z) - h * χ z) + A.indicator (fun z => h*z) z) -
        (χ ((r*h)*z) - (r*h) * χ z)) := by
    funext z
    rw [χ_by_eNorm (h*z)]
    by_cases hu : ‖h*z‖ₑ ≤ 1
    · have hn : z ∉ A := fun hz => (not_lt_of_ge hu) hz.1
      rw [ite_eq_left (hu.trans hm), ite_eq_left hu, indicator_of_notMem hn]
      ring
    by_cases hv : ‖h*z‖ₑ ≤ m
    · have hz : z ∈ A := ⟨lt_of_not_ge hu, hv⟩
      rw [ite_eq_left hv, ite_eq_right hu, indicator_of_mem hz]
      ring
    · have hn : z ∉ A := fun hz => hv hz.2
      rw [ite_eq_right hv, ite_eq_right hu, indicator_of_notMem hn]
      ring
  have hu : Integrable (fun z => (χ (h*z) - h * χ z) + A.indicator (fun z => h*z) z) ξ.ν :=
    (ξ.drift_integrable h).add hi
  rw [he, integral_sub (hu.const_mul r)
    (ξ.drift_integrable (r*h)), integral_const_mul, integral_add (ξ.drift_integrable h) hi,
    integral_indicator hA]
  unfold stoppedDrift drift A
  ring

/-- In the uncompensated range the centering in Chong's condition cancels
the drift for every choice of the retained integrand. -/
theorem localDrift_eq_zero_of_lt_one (ξ : Noise d P) (hc : Chong d ξ.ν ξ.b p q)
    (hpa : p ≤ a) (ha : a < 1) (H : Field d Ω) (R : MarkField d Ω) (ω : Ω) :
    ξ.localDrift a H R ω = 0 := by
  have he (h : ℝ) : ξ.drift h = ∫ z, χ (h*z) ∂ξ.ν := by
    have hm : MeasurableSet {z : ℝ | ‖h*z‖ₑ ≤ 1} :=
      measurableSet_le (measurable_const.mul measurable_id).eNorm measurable_const
    rw [ξ.drift_eq_compensator hc (hpa.trans_lt ha), ← integral_indicator hm]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Set.indicator, mem_ofPred_eq, χ_by_eNorm]
    split_ifs <;> rfl
  simp only [localDrift, correction, ite_eq_right ha.not_ge, zero_sub, integral_neg,
    he, add_neg_cancel, integral_zero]

end Noise

/-- The power of the weighted heat-kernel ratio is the terminal kernel. -/
theorem terminalKernel_eq_eNorm_ratio (ha : 0 < a) (W : HeatWindow) (l : ℝ)
    (x y : ST d) (hx : x.1 < W.S) (hxy : y.1 < x.1) :
    terminalKernel d W a 0 0 l x y =
      ‖heatWeight d W.R W.κ l x.1 x.2 *
        (heat d (x.1-y.1) (x.2-y.2) / heat d (W.T-y.1) y.2)‖ₑ ^ a := by
  have hw : 0 < heatWeight d W.R W.κ l x.1 x.2 :=
    heatWeight_pos d (W.variance_pos hx.le) _
  have hr := div_pos (heat_pos d (sub_pos.mpr hxy) (x.2-y.2))
    (heat_pos d (sub_pos.mpr (hxy.trans (hx.trans W.hST))) y.2)
  rw [Real.eNorm_eq_ofReal (mul_pos hw hr).le,
    ENNReal.ofReal_rpow_of_nonneg (mul_pos hw hr).le ha.le, ← mul_div_assoc]
  simp only [terminalKernel, hxy, ↓reduceIte, terminalIntegrand, add_sub_cancel,
    zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul, mul_one]

private def terminalRatio (T : ℝ) (x y : ST d) : ℝ :=
  if 0 < y.1 ∧ y.1 < x.1 then heat d (x.1-y.1) (x.2-y.2) / heat d (T-y.1) y.2
  else 0

private theorem measurable_terminalRatio (T : ℝ) (x : ST d) :
    Measurable (terminalRatio T x) := by
  unfold terminalRatio heat
  exact Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)) (by fun_prop) measurable_const

private theorem terminal_localDrift_eq {ξ : Noise d P} (ha : 1 ≤ a) (hn : 1 ≤ n)
    (H G : Field d Ω) (x : ST d) (hx : x.1 < W.S)
    (he : ∀ (y : ST d) (ω : Ω), H (y,ω) = if 0 < y.1 ∧ y.1 < x.1 then
      heat d (x.1-y.1) (x.2-y.2) / heat d (W.T-y.1) y.2 * G (y,ω) else 0)
    (ω : Ω) (hω : (x,ω) ∈ beforeLevel (ξ.characteristic ∘ G) n) :
    ξ.localDrift a H (terminalR ξ H G n) ω =
      ∫ y, terminalRatio W.T x y * ξ.stoppedDrift (G (y,ω)) n ∂window d W.S := by
  have h0 : ξ.drift 0 = 0 := by simp [Noise.drift, χ]
  unfold Noise.localDrift window
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards with y
    by_cases hy : 0 < y.1 ∧ y.1 < x.1
    · have hmem : (y,ω) ∈ beforeLevel (ξ.characteristic ∘ G) n := by
        obtain ⟨r,hr,hb⟩ := hω
        exact ⟨r,hy.2.trans hr,hb⟩
      simp only [Noise.correction, terminalR, terminalRatio, ha, hmem, true_and, he y ω, hy,
        ↓reduceIte]
      exact ξ.drift_after_scaling_cutoff _ _ (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)
    · simp [Noise.correction, terminalR, he y ω, hy, h0, ha, χ, terminalRatio]
  · intro y hy
    have hm : ¬(0 < y.1 ∧ y.1 < x.1) := fun hu => hy (hu.2.trans hx)
    simp [terminalRatio, hm]

private theorem terminal_power_bound {ξ : Noise d P} (ha : 1 ≤ a) (hn : 1 ≤ n)
    (W : HeatWindow) (l : ℝ) (G : Field d Ω) (x : ST d) (hG : Measurable G) (hx : x.1 < W.S)
    (ω : Ω) (hω : (x,ω) ∈ beforeLevel (ξ.characteristic ∘ G) n) :
    ‖heatWeight d W.R W.κ l x.1 x.2 *
      (∫ y, terminalRatio W.T x y * ξ.stoppedDrift (G (y,ω)) n ∂window d W.S)‖ₑ ^ a ≤
      ((n : ℝ≥0∞) ^ a * (n : ℝ≥0∞) ^ (a-1)) *
        ∫⁻ y, terminalKernel d W a 0 0 l x y *
          (beforeLevel (ξ.characteristic ∘ G) n).indicator (ξ.characteristic ∘ G) (y,ω)
            ∂window d W.S := by
  let w₀ := heatWeight d W.R W.κ l x.1 x.2
  let w := fun y : ST d => ‖w₀ * terminalRatio W.T x y‖ₑ
  let A := ξ.characteristic ∘ G
  let c := fun y : ST d => (beforeLevel A n).indicator A (y,ω)
  have hA : Measurable A := ξ.measurable_characteristic.comp hG
  have hc : Measurable c :=
    (hA.indicator (measurable_beforeLevel hA n)).comp (measurable_id.prodMk measurable_const)
  have hw : Measurable w := (measurable_const.mul (measurable_terminalRatio W.T x)).eNorm
  have hmass : (∫⁻ y, c y ∂window d W.S) ≤ n := by
    have hset : MeasurableSet {y | (y,ω) ∈ beforeLevel A n} :=
      (measurable_beforeLevel hA n).preimage (measurable_id.prodMk measurable_const)
    have h := stopped_mass A n W.S ω
    rw [← lintegral_indicator hset] at h
    exact h
  have hmain :
      ‖w₀ * (∫ y, terminalRatio W.T x y * ξ.stoppedDrift (G (y,ω)) n ∂window d W.S)‖ₑ ≤
        n * ∫⁻ y, c y * w y ∂window d W.S := by
    rw [← integral_const_mul, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono ?_)
    intro y
    by_cases hy : 0 < y.1 ∧ y.1 < x.1
    · have hmem : (y,ω) ∈ beforeLevel A n := by
        obtain ⟨r,hr,hb⟩ := hω
        exact ⟨r,hy.2.trans hr,hb⟩
      dsimp only [c, w]
      rw [indicator_of_mem hmem, ← mul_assoc, eNorm_mul, ← mul_assoc (n : ℝ≥0∞),
        mul_comm ((n : ℝ≥0∞) * _)]
      exact mul_le_mul' le_rfl (ξ.stoppedDrift_le _ (by exact_mod_cast hn))
    · simp [w, terminalRatio, hy]
  have hp := zero_lt_one.trans_le ha
  have hr := ENNReal.rpow_le_rpow hmain hp.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le] at hr
  refine hr.trans ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ((weighted_row_power ha hc hw).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hmass (sub_nonneg.mpr ha)) ?_))
  apply lintegral_mono
  intro y
  by_cases hy : 0 < y.1 ∧ y.1 < x.1
  · dsimp only
    rw [terminalKernel_eq_eNorm_ratio hp W l x y hx hy.2, mul_comm]
    simp only [c, A, w, w₀, terminalRatio, ite_eq_left hy, le_refl]
  · simp [w, terminalRatio, hy, ENNReal.zero_rpow_of_pos hp]

/-- Uniform bound for the stopped terminal drift. The coefficient is
n^a n^(a-1) for a ≥ 1 and zero below one. -/
theorem terminal_drift_bound {ξ : Noise d P}
    (hc : Chong d ξ.ν ξ.b p q) (hpa : p ≤ a) (hn : 1 ≤ n) (W : HeatWindow) (l : ℝ) :
    ∃ B : ℝ≥0, ∀ (H G : Field d Ω) (x : ST d), Measurable H → Measurable G → x.1 < W.S →
      (∀ (y : ST d) (ω : Ω), H (y,ω) = if 0 < y.1 ∧ y.1 < x.1 then
        heat d (x.1-y.1) (x.2-y.2) / heat d (W.T-y.1) y.2 * G (y,ω) else 0) →
      ∀ (ω : Ω), (x,ω) ∈ beforeLevel (ξ.characteristic ∘ G) n →
        ‖heatWeight d W.R W.κ l x.1 x.2 * ξ.localDrift a H (terminalR ξ H G n) ω‖ₑ ^ a ≤
          B * ∫⁻ y, terminalKernel d W a 0 0 l x y *
            (beforeLevel (ξ.characteristic ∘ G) n).indicator (ξ.characteristic ∘ G) (y,ω)
            ∂window d W.S := by
  rcases le_or_gt 1 a with ha | ha
  · let C := (n : ℝ≥0∞) ^ a * (n : ℝ≥0∞) ^ (a-1)
    have hC : C ≠ ∞ := ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (hc.hp.trans_le hpa).le (ENNReal.natCast_ne_top n))
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr ha) (ENNReal.natCast_ne_top n))
    refine ⟨C.toNNReal, ?_⟩
    intro H G x _ hG hx he ω hω
    rw [ENNReal.coe_toNNReal hC, terminal_localDrift_eq (W := W) ha hn H G x hx he ω hω]
    exact terminal_power_bound ha hn W l G x hG hx ω hω
  · refine ⟨0, ?_⟩
    intro H G x _ _ _ _ ω _
    rw [ξ.localDrift_eq_zero_of_lt_one hc hpa ha, mul_zero, eNorm_zero,
      ENNReal.zero_rpow_of_pos (hc.hp.trans_le hpa)]
    exact zero_le

end LevySHE
