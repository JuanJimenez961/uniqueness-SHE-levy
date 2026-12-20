module

public import LevySHE.Envelope
public import LevySHE.Spatial

@[expose] public section

open LevyIntegration

/-!
# The integrated Gaussian bound after (2.10)

For fixed input (s,y) the output time is written as s + r. The constants
are uniform in the input and in the time damping parameter l ≥ 0.
-/

open MeasureTheory Set Real
open scoped ENNReal NNReal

namespace LevySHE

variable {d : ℕ} {a R S T κ : ℝ}

/-- The weighted power of J at the output (s+r,x), used only for 0 < r < S-s. -/
noncomputable def terminalIntegrand (a R T κ l δ s r : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (δ * ‖x‖ ^ 2) *
    (heatWeight d R κ l (s+r) x * heat d r (x-y) / heat d (T-s) y) ^ a)

/-- The input-space decay of the time-space integral of the weighted terminal kernel.
The regularity restriction on a appears only in the finiteness of the constant. -/
theorem terminal_kernel_mass (hd : 0 < d) (ha : 0 < a) (has : a < 1 + 2 / (d : ℝ))
    (hS : 0 < S) (hRT : R < T) (hk : 1 ≤ κ) (hA : 0 < R - κ*S) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ ∃ C : ℝ≥0,
      ∀ s : ℝ, 0 ≤ s → s ≤ S → ∀ l : ℝ, 0 ≤ l → ∀ y : EuclideanSpace ℝ (Fin d),
        (∫⁻ r in Ioo 0 (S-s), ∫⁻ x, terminalIntegrand a R T κ l δ s r x y) ≤
          C * ENNReal.ofReal (exp (-b * ‖y‖ ^ 2)) := by
  have hk' : 0 < κ := by linarith
  have hSR : S < R := by linarith [le_mul_of_one_le_left hS.le hk]
  have hR := hS.trans hSR
  have hT := hR.trans hRT
  let c := terminalDecay R T
  have hc : 0 < c := terminalDecay_pos hR hRT
  let b := envelopeRate a c S
  have hb : 0 < b := envelopeRate_pos ha hc hS
  let A := ((R - κ*S) / T) ^ (-(d : ℝ) / 2) * (2*π) ^ (-(d : ℝ)/2)
  have hAp : 0 < A := by unfold A; positivity
  let G := fun (r : ℝ) (x y : EuclideanSpace ℝ (Fin d)) =>
    ENNReal.ofReal (r ^ (-a * d / 2) * exp (-b * ‖x-y‖ ^ 2 / r))
  let M := ∫⁻ r in Ioo 0 S, ∫⁻ x, G r x 0
  have hM : M ≠ ∞ := gaussian_envelope_finite hd hb hS has 0
  let C := ENNReal.ofReal (A ^ a) * M
  have hC : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
  refine ⟨a*c/2, b, by positivity, hb, C.toNNReal, ?_⟩
  intro s hs hsS l hl y
  let L := ENNReal.ofReal (A ^ a * exp (-b * ‖y‖ ^ 2))
  have heq : (C.toNNReal : ℝ≥0∞) * ENNReal.ofReal (exp (-b * ‖y‖ ^ 2)) = L * M := by
    rw [ENNReal.coe_toNNReal hC]
    unfold C L
    rw [ENNReal.ofReal_mul (by positivity), mul_right_comm]
  rw [heq]
  unfold M
  rw [← lintegral_const_mul' _ _ (show L ≠ ∞ from ENNReal.ofReal_ne_top)]
  refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioo_right (sub_le_self S hs)))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hrt : s+r ≤ S := by linarith [hr.2]
  have hrs : r ≤ S := by linarith
  have hr0 := hr.1
  have hG : (∫⁻ x, G r x 0) = ∫⁻ x, G r x y :=
    (gaussian_envelope_mass hb hr0 a 0).trans (gaussian_envelope_mass hb hr0 a y).symm
  rw [hG, ← lintegral_const_mul' _ _ (show L ≠ ∞ from ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro x
  have hJ := heat_terminal_le d hs (lt_add_of_pos_right s hr0) hrt hRT hk hA hl x y
  rw [add_sub_cancel_left] at hJ
  have hvar : 0 < R - κ * (s+r) := by nlinarith
  have hT' : 0 < T-s := by linarith
  have hpos : 0 ≤ heatWeight d R κ l (s+r) x * heat d r (x-y) / heat d (T-s) y :=
    (div_pos (mul_pos (heatWeight_pos d hvar _) (heat_pos d hr0 _)) (heat_pos d hT' _)).le
  have h := weighted_envelope_le d ha hc hr0 hrs hAp.le x y hpos hJ
  change _ ≤ L * G r x y
  unfold L G
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

end LevySHE
