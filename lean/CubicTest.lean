import Iterate
import Moments

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- An odd cubic about the midpoint, vanishing one unit beyond each edge. -/
def cubic (d x : ℝ) : ℝ := mid d x * ((d / 2 + 1) ^ 2 - (mid d x) ^ 2)

/-- The contraction factor of the cubic test for the normalized average. -/
def oddRate (d : ℝ) : ℝ := 1 - 1 / (d / 2 + 1) ^ 2

/-- The cubic is continuous on the whole extended interval. -/
lemma cubic_c (d : ℝ) : Continuous (cubic d) :=
  (mid_c d).mul (continuous_const.sub (mid2_c d))

/-- The integral over the full window loses exactly twice the centered coordinate. -/
lemma cubic_full (d x : ℝ) :
    (∫ y in x - 1..x + 1, cubic d y) = 2 * (cubic d x - mid d x) := by
  calc
    _ = ∫ y in x - 1..x + 1, (d / 2 + 1) ^ 2 * (y - d / 2) - (y - d / 2) ^ 3 := by
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only [cubic, mid]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_right
        (fun t : ℝ ↦ (d / 2 + 1) ^ 2 * t - t ^ 3) (d / 2),
        intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul, integral_id, integral_pow]
      unfold cubic mid
      norm_num
      ring

/-- Truncation at the right edge only decreases the full cubic integral. -/
theorem cubic_test {d x : ℝ} (hd : 2 ≤ d) (hx : x ∈ Icc (d / 2) d) :
    smooth d (cubic d) x ≤ 2 * oddRate d * cubic d x := by
  have hl : lo x = x - 1 := max_eq_right (by linarith [hx.1])
  have hr : d / 2 ≤ hi d x := le_min (by linarith) (by linarith [hx.1])
  have ht : 0 ≤ ∫ y in hi d x..x + 1, cubic d y := by
    apply intervalIntegral.integral_nonneg (min_le_right _ _)
    intro y hy
    have hm : 0 ≤ mid d y := sub_nonneg.mpr (hr.trans hy.1)
    have hu : mid d y ≤ d / 2 + 1 := by
      unfold mid
      linarith [hy.2, hx.2]
    exact mul_nonneg hm (sub_nonneg.mpr (pow_le_pow_left₀ hm hu 2))
  have hb : cubic d x / (d / 2 + 1) ^ 2 ≤ mid d x := by
    have hp : 0 < d / 2 + 1 := by linarith
    apply (div_le_iff₀ (pow_pos hp 2)).mpr
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sub_nonneg.mpr hx.1)
  calc
    _ ≤ ∫ y in x - 1..x + 1, cubic d y := by
      rw [smooth, hl, ← intervalIntegral.integral_add_adjacent_intervals
        ((cubic_c d).intervalIntegrable (x - 1) (hi d x))
        ((cubic_c d).intervalIntegrable (hi d x) (x + 1))]
      exact le_add_of_nonneg_right ht
    _ = 2 * (cubic d x - mid d x) := cubic_full d x
    _ ≤ _ := by
      rw [div_eq_mul_inv] at hb
      rw [oddRate, one_div]
      linarith only [hb]

#print axioms cubic_test

end
end Slit
