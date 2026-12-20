module

public import LevyIntegration.Scalar
public import LevySHE.Clock
public import LevySHE.TerminalDrift

@[expose] public section

open LevyIntegration

/-!
# The stopped terminal moment estimate

On the event that no mark has been rejected, the stochastic convolution
can be estimated by retaining only the jumps below the terminal cutoff.
The weight is deterministic at each observation point. We apply the scalar
moment estimate there, then integrate the mark and drift bounds in probability.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Classical

noncomputable section
namespace LevySHE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {W : HeatWindow} {k a l : ℝ} {n : ℕ} {x : ST d}
  {f g Y H G : Field d Ω}

private theorem measurable_enorm_cut {X : Type*} {m : MeasurableSpace X} {u : X → ℝ}
    (hu : Measurable[m] u) (n : ℕ) : MeasurableSet[m] {q | ‖u q‖ₑ ≤ (n:ℝ≥0∞)} :=
  measurableSet_le hu.eNorm measurable_const

private theorem terminalR_predictable (hH : ξ.Predictable H) (hG : ξ.Predictable G)
    (hf : ξ.admissible G) (n : ℕ) : ξ.RealPredictable (terminalR ξ H G n) := by
  constructor
  · unfold terminalR Function.uncurry
    apply Measurable.ite
    · exact ((measurable_beforeLevel (ξ.measurable_characteristic.comp hG.measurable) n).preimage
        ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).inter
        (measurableSet_le ((hG.measurable.comp
          ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
          (measurable_snd.comp measurable_snd)).eNorm measurable_const)
    · exact (hH.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
        measurable_fst)).mul (measurable_snd.comp measurable_snd)
    · exact measurable_const
  · have hz : Measurable[(ξ.F.predictable.prod (borel (Space d))).prod (borel ℝ)]
        (fun q : ((ℝ≥0 × Ω) × Space d) × ℝ => q.2) := by
      rw [← BorelSpace.measurable_eq (α := ℝ)]
      exact measurable_snd
    have hgm : Measurable[(ξ.F.predictable.prod (borel (Space d))).prod (borel ℝ)]
        (fun q : ((ℝ≥0 × Ω) × Space d) × ℝ =>
          G (((q.1.1.1 : ℝ), q.1.2), q.1.1.2) * q.2) :=
      (hG.predictable.comp measurable_fst).mul hz
    unfold terminalR
    apply Measurable.ite
    · exact ((hG.beforeLevel_set hf n).preimage (measurable_fst.comp measurable_fst)).inter
        (measurable_enorm_cut hgm n)
    · exact (hH.predictable.comp measurable_fst).mul hz
    · exact measurable_const

omit [MeasurableSpace Ω] in
/-- Every input to an interior output lies strictly before the terminal test. -/
private theorem terminal_factor (W : HeatWindow) (hx : x.1 < W.S)
    (f g : Field d Ω) (y : ST d) (ω : Ω) :
    (integrand id f x.1 x.2 - integrand id g x.1 x.2) (y,ω) =
      if 0 < y.1 ∧ y.1 < x.1 then
        heat d (x.1-y.1) (x.2-y.2) / heat d (W.T-y.1) y.2 *
          (test W.T id f - test W.T id g) (y,ω)
      else 0 := by
  by_cases hy : 0 < y.1 ∧ y.1 < x.1
  · have ht : 0 < y.1 ∧ y.1 < W.T := ⟨hy.1, hy.2.trans (hx.trans W.hST)⟩
    have hne := (heat_pos d (sub_pos.mpr ht.2) y.2).ne'
    simp only [Pi.sub_apply, integrand, test, ite_eq_left hy, ite_eq_left ht, id_eq, zero_sub,
      show heat d (W.T-y.1) (-y.2) = heat d (W.T-y.1) y.2 by simp [heat]]
    rw [← mul_sub, ← mul_sub, ← mul_assoc, div_mul_cancel₀ _ hne]
  · simp [integrand, hy]

private theorem terminal_agrees (pair : ConvolutionPair ξ W f g Y) (hn : 1 ≤ n)
    (k : ℝ) (x : ST d) :
    let H := integrand id f x.1 x.2 - integrand id g x.1 x.2
    let G := test W.T id f - test W.T id g
    ξ.Agrees H (terminalR ξ H G n) (event ξ W.T k f g n x) := by
  let _ := ξ.sigmaFinite
  intro H G
  filter_upwards [pair.event_past k n x, pair.test_admissible] with ω he hf
  intro hω
  obtain ⟨hpast, hz⟩ := he hω
  have heq (m : Mark d) (h : ¬ (0 < m.1.1 ∧ m.1.1 < x.1)) :
      terminalR ξ H G n ω m = H (m.1,ω) * m.2 := by
    have h0 : H (m.1,ω) = 0 := by simp [H, integrand, h]
    simp [terminalR, h0]
  constructor
  · rw [ae_iff]
    refine measure_mono_null ?_ hz
    intro m hm
    by_cases h : 0 < m.1.1 ∧ m.1.1 < x.1
    · refine ⟨h, Or.inl ?_⟩
      by_contra! habs
      have hn' : ‖G (m.1,ω)*m.2‖ₑ ≤ (n:ℝ≥0∞) := by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_natCast]
        exact habs
      exact hm (ite_eq_left ⟨(hpast m.1 h.2).1, hn'⟩)
    · exact (hm (heq m h)).elim
  · let U := {m : Mark d | (n:ℝ≥0∞) < ‖G (m.1,ω)*m.2‖ₑ}
    have hu : MeasurableSet U := measurableSet_lt measurable_const
      ((pair.test_pred.measurable.comp (measurable_fst.prodMk measurable_const)).mul
        measurable_snd).eNorm
    refine ne_top_of_le_ne_top (show ξ.intensity U ≠ ∞ from ?_) (measure_mono ?_)
    · rw [Noise.intensity, Measure.prod_apply hu]
      exact ne_top_of_le_ne_top hf (lintegral_mono fun y =>
        ξ.transformed_tail_le (G (y,ω)) (Nat.one_le_cast.mpr hn))
    · intro m hm
      by_cases h : 0 < m.1.1 ∧ m.1.1 < x.1
      · exact lt_of_not_ge fun hn' => hm (ite_eq_left ⟨(hpast m.1 h.2).1, hn'⟩)
      · exact (hm (heq m h)).elim

/-- Both scalar estimates are bounded by the same random integral. -/
private def budget (A : ST d × Ω → ℝ≥0∞) (n : ℕ) (W : HeatWindow) (a l : ℝ)
    (x : ST d) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y, terminalKernel d W a 0 0 l x y *
    (1 + (beforeLevel A n).indicator A (y,ω)) ∂window d W.S

private theorem budget_measurable {A : ST d × Ω → ℝ≥0∞} (hA : Measurable A) :
    Measurable (budget A n W a l x) := by
  have hk : Measurable (terminalKernel d W a 0 0 l x) :=
    (measurable_terminalKernel d W a 0 0 l).comp measurable_prodMk_left
  exact ((hk.comp measurable_fst).mul
    (measurable_const.add (hA.indicator (measurable_beforeLevel hA n)))).lintegral_prod_left'

private theorem budget_expectation [IsProbabilityMeasure P]
    {A : ST d × Ω → ℝ≥0∞} (hA : Measurable A) :
    (∫⁻ ω, budget A n W a l x ω ∂P) =
      ∫⁻ y, terminalKernel d W a 0 0 l x y * source P A 0 n y ∂window d W.S := by
  have hk : Measurable (terminalKernel d W a 0 0 l x) :=
    (measurable_terminalKernel d W a 0 0 l).comp measurable_prodMk_left
  have hm := hA.indicator (measurable_beforeLevel hA n)
  have h : Measurable (fun z : ST d × Ω =>
      terminalKernel d W a 0 0 l x z.1 * (1 + (beforeLevel A n).indicator A z)) :=
    (hk.comp measurable_fst).mul (measurable_const.add hm)
  unfold budget
  rw [← lintegral_prod_symm _ h.aemeasurable, lintegral_prod _ h.aemeasurable]
  apply lintegral_congr
  intro y
  have hmy : Measurable (fun ω => 1 + (beforeLevel A n).indicator A (y,ω)) :=
    measurable_const.add (hm.comp measurable_prodMk_left)
  dsimp only
  rw [lintegral_const_mul _ hmy,
    lintegral_add_left measurable_const]
  simp [source]

private theorem terminal_mark (W : HeatWindow) (hx : x.1 < W.S) (ha : 0 < a)
    (hn : 1 ≤ n) {B C : ℝ≥0}
    (hmark : ∀ h, scaledMoment ξ.ν a h ≤ C + B * ξ.characteristic h)
    (hfac : ∀ (y : ST d) (ω : Ω), H (y,ω) =
      if 0 < y.1 ∧ y.1 < x.1 then
        heat d (x.1-y.1) (x.2-y.2) / heat d (W.T-y.1) y.2 * G (y,ω) else 0)
    (l : ℝ) (y : ST d) (ω : Ω) :
    ‖heatWeight d W.R W.κ l x.1 x.2‖ₑ ^ a *
        (∫⁻ z, ‖terminalR ξ H G n ω (y,z)‖ₑ ^ a ∂ξ.ν) ≤
      ((n : ℝ≥0∞) ^ a * (C+B : ℝ≥0)) *
        (terminalKernel d W a 0 0 l x y *
          (1 + (beforeLevel (ξ.characteristic ∘ G) n).indicator (ξ.characteristic ∘ G) (y,ω))) := by
  by_cases hy : 0 < y.1 ∧ y.1 < x.1
  swap
  · simp [terminalR, hfac y ω, hy, ENNReal.zero_rpow_of_pos ha]
  by_cases hs : (y,ω) ∈ beforeLevel (ξ.characteristic ∘ G) n
  swap
  · simp [terminalR, hs, ENNReal.zero_rpow_of_pos ha]
  let r := heat d (x.1-y.1) (x.2-y.2) / heat d (W.T-y.1) y.2
  have hk := terminalKernel_eq_eNorm_ratio ha W l x y hx hy.2
  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ ha.le] at hk
  have hi : (∫⁻ z, ‖terminalR ξ H G n ω (y,z)‖ₑ ^ a ∂ξ.ν) =
      ‖r‖ₑ ^ a * scaledCutMoment ξ.ν a (G (y,ω)) n := by
    unfold scaledCutMoment
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ha.le eNorm_ne_top),
      ← lintegral_indicator (measurable_enorm_cut (u := fun z : ℝ => G (y,ω)*z)
        (measurable_const.mul measurable_id) n)]
    apply lintegral_congr
    intro z
    by_cases hz : ‖G (y,ω) * z‖ₑ ≤ (n:ℝ≥0∞) <;> rw [eNorm_mul] at hz
    · simp [terminalR, hs, hz, hfac y ω, hy, indicator, r, mul_assoc, eNorm_mul,
        ENNReal.mul_rpow_of_nonneg _ _ ha.le]
    · simp [terminalR, hs, hz, indicator, ENNReal.zero_rpow_of_pos ha]
  rw [hi, ← mul_assoc, ← hk, indicator_of_mem hs, Function.comp_apply, ENNReal.coe_add,
    mul_left_comm ((n:ℝ≥0∞)^a * _), mul_assoc ((n:ℝ≥0∞)^a)]
  apply mul_le_mul' le_rfl
  refine (scaledCutMoment_le ξ.ν ha _ (Nat.one_le_cast.mpr hn)).trans
    (mul_le_mul' le_rfl ((hmark _).trans ?_))
  rw [mul_add, mul_one]
  exact add_le_add le_self_add (mul_le_mul' le_add_self le_rfl)

private theorem terminal_jump (W : HeatWindow) (hx : x.1 < W.S) (ha : 0 < a)
    (hn : 1 ≤ n) {B C : ℝ≥0}
    (hmark : ∀ h, scaledMoment ξ.ν a h ≤ C + B * ξ.characteristic h)
    (hfac : ∀ (y : ST d) (ω : Ω), H (y,ω) =
      if 0 < y.1 ∧ y.1 < x.1 then
        heat d (x.1-y.1) (x.2-y.2) / heat d (W.T-y.1) y.2 * G (y,ω) else 0)
    (hR : ξ.RealPredictable (terminalR ξ H G n)) (l : ℝ) (ω : Ω) :
    ‖heatWeight d W.R W.κ l x.1 x.2‖ₑ ^ a *
        (∫⁻ m, ‖terminalR ξ H G n ω m‖ₑ ^ a ∂ξ.intensity) ≤
      ((n : ℝ≥0∞) ^ a * (C+B : ℝ≥0)) * budget (ξ.characteristic ∘ G) n W a l x ω := by
  let _ := ξ.sigmaFinite
  have hm : Measurable (fun m => ‖terminalR ξ H G n ω m‖ₑ ^ a) :=
    (hR.measurable.comp measurable_prodMk_left).eNorm.pow_const _
  have hK : (n : ℝ≥0∞) ^ a * (C+B : ℝ≥0) ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ha.le (ENNReal.natCast_ne_top n)) ENNReal.coe_ne_top
  have hw := ENNReal.rpow_ne_top_of_nonneg ha.le
    (eNorm_ne_top (x := heatWeight d W.R W.κ l x.1 x.2))
  have hset : MeasurableSet {y : ST d | y.1 < W.S} :=
    measurableSet_lt measurable_fst measurable_const
  rw [Noise.intensity, lintegral_prod _ hm.aemeasurable, ← lintegral_const_mul' _ _ hw,
    budget, window, ← lintegral_const_mul' _ _ hK, ← lintegral_indicator hset]
  apply lintegral_mono
  intro y
  by_cases hy : y.1 < W.S
  · rw [indicator_of_mem (show y ∈ {z : ST d | z.1 < W.S} from hy)]
    exact terminal_mark W hx ha hn hmark hfac l y ω
  · have hnxy : ¬ (0 < y.1 ∧ y.1 < x.1) := fun h => hy (h.2.trans hx)
    simp [terminalR, hfac y ω, hnxy, ENNReal.zero_rpow_of_pos ha]

private theorem moment_sum (ha : 0 < a) (u v w : ℝ) :
    ‖w*u‖ₑ ^ a ≤ (2 : ℝ≥0∞)^a *
      (‖w‖ₑ^a * ‖u-v‖ₑ^a + ‖w*v‖ₑ^a) := by
  have h : ‖w*u‖ₑ ≤ ‖w*(u-v)‖ₑ + ‖w*v‖ₑ := by
    simpa only [mul_sub, sub_add_cancel] using eNorm_add_le (w*(u-v)) (w*v)
  have h' : ‖w*u‖ₑ ≤ 2 * max ‖w*(u-v)‖ₑ ‖w*v‖ₑ := by
    rw [two_mul]
    exact h.trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (ENNReal.rpow_le_rpow h' ha.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ← ENNReal.mul_rpow_of_nonneg ‖w‖ₑ ‖u-v‖ₑ ha.le,
    ← eNorm_mul]
  apply mul_le_mul' le_rfl
  rcases le_total ‖w*(u-v)‖ₑ ‖w*v‖ₑ with hle | hle
  · rw [max_eq_right hle]
    exact le_add_self
  · rw [max_eq_left hle]
    exact le_self_add

private theorem combine_moments (ha : 0 < a) {I D : Ω → ℝ} {w₀ : ℝ}
    {E : Set Ω} (hE : MeasurableSet E) {A : Ω → ℝ≥0∞} (hA : Measurable A)
    {B C : ℝ≥0∞} (hB : B ≠ ∞)
    (hjump : ‖w₀‖ₑ^a * (∫⁻ ω in E, ‖I ω - D ω‖ₑ ^ a ∂P) ≤ C * ∫⁻ ω, A ω ∂P)
    (hdrift : ∀ ω ∈ E, ‖w₀ * D ω‖ₑ ^ a ≤ B * A ω) :
    (∫⁻ ω in E, ‖w₀ * I ω‖ₑ ^ a ∂P) ≤ (2:ℝ≥0∞)^a * (C+B) * ∫⁻ ω, A ω ∂P := by
  have h2 := ENNReal.rpow_ne_top_of_nonneg ha.le (show (2:ℝ≥0∞) ≠ ∞ by simp)
  have hw := ENNReal.rpow_ne_top_of_nonneg ha.le (eNorm_ne_top (x := w₀))
  have hs : (∫⁻ ω in E, ‖w₀ * I ω‖ₑ ^ a ∂P) ≤
      ∫⁻ ω in E, (2:ℝ≥0∞)^a * (‖w₀‖ₑ^a * ‖I ω - D ω‖ₑ^a + B * A ω) ∂P :=
    setLIntegral_mono' hE fun ω hω => (moment_sum ha (I ω) (D ω) w₀).trans
      (mul_le_mul' le_rfl (add_le_add le_rfl (hdrift ω hω)))
  have hm : Measurable (fun ω => B * A ω) := measurable_const.mul hA
  rw [lintegral_const_mul' _ _ h2, lintegral_add_right _ hm,
    lintegral_const_mul' _ _ hw, lintegral_const_mul' _ _ hB] at hs
  rw [mul_assoc, add_mul]
  exact hs.trans (mul_le_mul' le_rfl (add_le_add hjump (mul_le_mul' le_rfl
    (setLIntegral_le_lintegral E A))))

/-- The scalar inequalities yield the terminal moment estimate for every
pair of admissible convolutions. -/
theorem stoppedMomentLaw_of_scalar (ξ : Noise d P) (lin : ξ.Linear)
    (mom : ∀ p : ℝ, 0 < p → p ≤ 2 → ξ.LocalMoment p) : StoppedMomentLaw ξ := by
  let _ := ξ.isProbability
  intro p q a k W hc hpa ha2 _ hmark _ f g Y pair n hn l _
  have ha : 0 < a := hc.hp.trans_le hpa
  obtain ⟨C,B,hmark⟩ := hmark
  obtain ⟨M,hmom⟩ := mom a ha ha2
  obtain ⟨D,hdrift⟩ := terminal_drift_bound (ξ := ξ) hc hpa hn W l
  let K := (n : ℝ≥0∞)^a * (C+B : ℝ≥0)
  have hK : K ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ha.le (ENNReal.natCast_ne_top n)) ENNReal.coe_ne_top
  let L := (2:ℝ≥0∞)^a * (M*K + D)
  have hL : L ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ha.le (by simp))
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hK, ENNReal.coe_ne_top⟩)
  refine ⟨L.toNNReal, ?_⟩
  have hx : ∀ᵐ x ∂window d W.S, x.1 < W.S :=
    ae_restrict_mem (measurableSet_lt measurable_fst measurable_const)
  filter_upwards [hx, pair.represented] with x hxs hrep
  obtain ⟨I,J,hi,hj,hY⟩ := hrep
  let H := integrand id f x.1 x.2 - integrand id g x.1 x.2
  let G := test W.T id f - test W.T id g
  let R := terminalR ξ H G n
  let w₀ := heatWeight d W.R W.κ l x.1 x.2
  let A := ξ.characteristic ∘ G
  let E := event ξ W.T k f g n x
  have hA : Measurable A := ξ.measurable_characteristic.comp pair.test_pred.measurable
  have hE : MeasurableSet E := pair.event_measurable k n x
  have h₁ := pair.first.integrand measurable_id x.1 x.2
  have h₂ := pair.second.integrand measurable_id x.1 x.2
  have hH : ξ.Predictable H := h₁.sub h₂
  have hR : ξ.RealPredictable R :=
    terminalR_predictable hH pair.test_pred pair.test_admissible n
  have hm := hmom hH (lin h₁ h₂ hi hj) hR hE (terminal_agrees pair hn k x)
  have hfac := terminal_factor W hxs f g
  have hJ : ‖w₀‖ₑ^a * (∫⁻ ω in E, ‖(I-J) ω - ξ.localDrift a H R ω‖ₑ ^ a ∂P) ≤
      M*K * ∫⁻ ω, budget A n W a l x ω ∂P := by
    refine (mul_le_mul' le_rfl hm).trans ?_
    rw [mul_left_comm, mul_assoc (M:ℝ≥0∞),
      ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ha.le eNorm_ne_top),
      ← lintegral_const_mul' _ _ hK]
    exact mul_le_mul' le_rfl (lintegral_mono fun ω =>
      terminal_jump W hxs ha hn hmark hfac hR l ω)
  have hD : ∀ ω ∈ E, ‖w₀ * ξ.localDrift a H R ω‖ₑ^a ≤ D * budget A n W a l x ω := by
    intro ω hω
    refine (hdrift H G x hH.measurable pair.test_pred.measurable hxs hfac ω hω.1).trans ?_
    exact mul_le_mul' le_rfl (lintegral_mono fun _ => mul_le_mul' le_rfl le_add_self)
  have h := combine_moments ha hE (budget_measurable hA) ENNReal.coe_ne_top hJ hD
  rw [budget_expectation hA, ← lintegral_indicator hE] at h
  rw [ENNReal.coe_toNNReal hL]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h
  filter_upwards [hY] with ω hω
  by_cases he : ω ∈ E
  · rw [indicator_of_mem (show (x,ω) ∈ active ξ W.T k id f g n from he),
      indicator_of_mem he, hω]
    rfl
  · rw [indicator_of_notMem (show (x,ω) ∉ active ξ W.T k id f g n from he),
      indicator_of_notMem he, mul_zero, eNorm_zero, ENNReal.zero_rpow_of_pos ha]

end LevySHE
