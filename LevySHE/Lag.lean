module

public import LevySHE.Terminal
public import LevySHE.Window

@[expose] public section

open LevyIntegration

/-!
# From lags to the full terminal kernel

The source weight exp(-b‖y‖²) is absorbed into the input. The resulting
column bound is uniform in the source point and in the damping parameter.
-/

open MeasureTheory Set Real
open scoped ENNReal NNReal

namespace LevySHE

/-- Time translation on the heat kernel's support, written for nonnegative integrals. -/
theorem lag_lintegral {s S : ℝ} (hs : 0 ≤ s) (f : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioo 0 S, if s < t then f (t-s) else 0) =
      ∫⁻ r in Ioo 0 (S-s), f r := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_add_left_eq_self _ s]
  apply lintegral_congr
  intro r
  by_cases h : r ∈ Ioo 0 (S-s)
  · have hm : s+r ∈ Ioo 0 S := ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_mem hm, indicator_of_mem h, ite_eq_left (by linarith [h.1] : s < s+r),
      add_sub_cancel_left]
  · rw [indicator_of_notMem h]
    by_cases h' : s+r ∈ Ioo 0 S
    · have hle : s+r ≤ s := by
        by_contra! hlt
        exact h ⟨by linarith, by linarith [h'.2]⟩
      rw [indicator_of_mem h', ite_eq_right (not_lt_of_ge hle)]
    · rw [indicator_of_notMem h']

/-- The weight acts on the interior window. The denominator uses the test at T. -/
noncomputable def terminalKernel (d : ℕ) (W : HeatWindow) (a δ b l : ℝ) (x y : ST d) : ℝ≥0∞ :=
  if y.1 < x.1 then
    terminalIntegrand a W.R W.T W.κ l δ y.1 (x.1-y.1) x.2 y.2 *
      ENNReal.ofReal (exp (b * ‖y.2‖ ^ 2))
  else 0

theorem measurable_terminalKernel (d : ℕ) (W : HeatWindow) (a δ b l : ℝ) :
    Measurable (Function.uncurry (terminalKernel d W a δ b l)) := by
  unfold Function.uncurry terminalKernel terminalIntegrand heatWeight heat
  apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
  · fun_prop
  · exact measurable_const

/-- Integrate a causal column on a time-space window by translating time to the lag. -/
theorem window_lag_integral {d : ℕ} (S : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (F : ℝ → Space d → ℝ≥0∞)
    (hm : Measurable (fun z : ST d => if s < z.1 then F (z.1-s) z.2 else 0)) :
    (∫⁻ z : ST d, if s < z.1 then F (z.1-s) z.2 else 0 ∂window d S) =
      ∫⁻ r in Ioo 0 (S-s), ∫⁻ x, F r x := by
  rw [window_eq, lintegral_prod _ hm.aemeasurable,
    ← lag_lintegral hs (fun r => ∫⁻ x, F r x)]
  apply lintegral_congr
  intro t
  by_cases h : s < t <;> simp [h]

/-- The spatial input decay from the lag estimate cancels the positive input
factor in the kernel. The resulting bound is uniform on the whole time window. -/
theorem terminalKernel_mass {d : ℕ} {a : ℝ} (W : HeatWindow)
    (hd : 0 < d) (ha : 0 < a) (has : a < 1 + 2 / (d : ℝ)) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ ∃ C : ℝ≥0,
      ∀ l : ℝ, 0 ≤ l → ∀ᵐ y ∂window d W.S,
        (∫⁻ x, terminalKernel d W a δ b l x y ∂window d W.S) ≤ C := by
  obtain ⟨δ, b, hδ, hb, C, hC⟩ :=
    terminal_kernel_mass hd ha has W.hS W.hRT W.hκ.le W.margin
  refine ⟨δ, b, hδ, hb, C, ?_⟩
  intro l hl
  have hmem : ∀ᵐ y ∂window d W.S, y.1 ∈ Ioo 0 W.S := by
    rw [window_eq]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hmem] with y hy
  let J := fun r (x : Space d) => terminalIntegrand a W.R W.T W.κ l δ y.1 r x y.2
  let M := ENNReal.ofReal (exp (b * ‖y.2‖ ^ 2))
  have hM : M ≠ ∞ := ENNReal.ofReal_ne_top
  have hK : Measurable (fun x => terminalKernel d W a δ b l x y) :=
    (measurable_terminalKernel d W a δ b l).comp (measurable_id.prodMk measurable_const)
  calc
    _ = ∫⁻ r in Ioo 0 (W.S-y.1), ∫⁻ x : Space d, J r x * M :=
      window_lag_integral W.S hy.1.le (fun r x => J r x * M) hK
    _ = (∫⁻ r in Ioo 0 (W.S-y.1), ∫⁻ x : Space d, J r x) * M := by
      simp only [lintegral_mul_const' _ _ hM]
    _ ≤ C * ENNReal.ofReal (exp (-b * ‖y.2‖ ^ 2)) * M :=
      mul_le_mul' (hC y.1 hy.1.le hy.2.le l hl y.2) le_rfl
    _ = C := by
      unfold M
      rw [mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, neg_mul,
        neg_add_cancel, exp_zero, ENNReal.ofReal_one, mul_one]

end LevySHE
