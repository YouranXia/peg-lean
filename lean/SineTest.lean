import Eigen
import Survival
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Truncating the unit window removes only nonpositive parts of the first sine mode. -/
theorem sine_sub {d x : ℝ} (hd : 1 ≤ d) (hx : x ∈ Icc 0 d) :
    2 * (Real.sin (Real.pi / d) / (Real.pi / d)) * Real.sin (Real.pi / d * x) ≤
      ∫ y in lo x..hi d x, Real.sin (Real.pi / d * y) := by
  let a := Real.pi / d
  have hd' : 0 < d := by linarith
  have ha : 0 < a := div_pos Real.pi_pos hd'
  have had : a * d = Real.pi := div_mul_cancel₀ _ hd'.ne'
  have hfull : (∫ y in x-1..x+1, Real.sin (a * y)) =
      2 * (Real.sin a / a) * Real.sin (a * x) := by
    rw [intervalIntegral.integral_comp_mul_left Real.sin ha.ne', integral_sin,
      smul_eq_mul, mul_sub a x 1, mul_add a x 1, mul_one, Real.cos_sub, Real.cos_add]
    ring
  have hi' : ∀ b c, IntervalIntegrable (fun y ↦ Real.sin (a * y)) volume b c :=
    (show Continuous (fun y ↦ Real.sin (a * y)) by fun_prop).intervalIntegrable
  have hl : (∫ y in x-1..lo x, Real.sin (a * y)) ≤ 0 := by
    by_cases h : 0 ≤ x-1
    · rw [lo, max_eq_right h, intervalIntegral.integral_same]
    · rw [lo, max_eq_left (le_of_not_ge h)]
      apply int_nonpos (le_of_not_ge h)
      intro y hy
      apply Real.sin_nonpos_of_nonpos_of_neg_pi_le (mul_nonpos_of_nonneg_of_nonpos ha.le hy.2)
      have hy' : -d ≤ y := by linarith [hx.1, hy.1]
      simpa only [mul_neg, had] using mul_le_mul_of_nonneg_left hy' ha.le
  have hr : (∫ y in hi d x..x+1, Real.sin (a * y)) ≤ 0 := by
    by_cases h : x+1 ≤ d
    · rw [hi, min_eq_right h, intervalIntegral.integral_same]
    · rw [hi, min_eq_left (le_of_not_ge h)]
      apply int_nonpos (le_of_not_ge h)
      intro y hy
      have hy' : y - d ≤ d := by linarith [hx.2, hy.2]
      rw [show a * y = a * (y - d) + Real.pi by rw [mul_sub, had, sub_add_cancel],
        Real.sin_add_pi, neg_nonpos]
      apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ha.le (sub_nonneg.mpr hy.1))
      exact (mul_le_mul_of_nonneg_left hy' ha.le).trans_eq had
  change 2 * (Real.sin a / a) * Real.sin (a * x) ≤ ∫ y in lo x..hi d x, Real.sin (a * y)
  rw [← hfull, ← intervalIntegral.integral_add_adjacent_intervals
    (hi' (x-1) (lo x)) (hi' (lo x) (x+1)), ← intervalIntegral.integral_add_adjacent_intervals
    (hi' (lo x) (hi d x)) (hi' (hi d x) (x+1))]
  linarith only [hl, hr]

#print axioms sine_sub
end
end Slit
