import Eigen
import Smoothing

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Integrate the two bounds on the distance from the midpoint along an omitted tail. -/
private lemma exit_tail {d a b : ℝ} (hd : 0 < d) (hab : a ≤ b)
    (h : a < b → ∀ y ∈ Icc a b, d/2 ≤ |mid d y| ∧ |mid d y| ≤ d/2 + 1) :
    (d/2)^2 * (b-a) ≤ (∫ y in a..b, (mid d y)^2) ∧
    (∫ y in a..b, (mid d y)^2) ≤ (d/2 + 1)^2 * (b-a) := by
  rcases hab.eq_or_lt with he | hlt
  · simp [he]
  have hb : (∫ _ in a..b, (d/2)^2) ≤ (∫ y in a..b, (mid d y)^2) ∧
      (∫ y in a..b, (mid d y)^2) ≤ (∫ _ in a..b, (d/2 + 1)^2) := by
    constructor
    · apply intervalIntegral.integral_mono_on hab intervalIntegrable_const
        ((mid2_c d).intervalIntegrable _ _)
      intro y hy
      rw [sq_le_sq, abs_of_nonneg (show 0 ≤ d/2 by positivity)]
      exact (h hlt y hy).1
    · apply intervalIntegral.integral_mono_on hab ((mid2_c d).intervalIntegrable _ _)
        intervalIntegrable_const
      intro y hy
      rw [sq_le_sq, abs_of_nonneg (show 0 ≤ d/2 + 1 by positivity)]
      exact (h hlt y hy).2
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b-a)] using hb

/-- The lost second moment is bounded by the lost mass times the squared exit distances. -/
theorem exit_test {d x : ℝ} (hd : 0 < d) (hx : x ∈ Icc 0 d) :
    (d/2)^2 * (2 - mass 1 d x) ≤
      2*((mid d x)^2 + 1/3) - (∫ y in lo x..hi d x, (mid d y)^2) ∧
    2*((mid d x)^2 + 1/3) - (∫ y in lo x..hi d x, (mid d y)^2) ≤
      (d/2 + 1)^2 * (2 - mass 1 d x) := by
  have hfull : (∫ y in x-1..x+1, (mid d y)^2) = 2*((mid d x)^2 + 1/3) := by
    calc
      _ = ∫ y in x-1..x+1, 1*(y-x)^2 + (2*mid d x)*(y-x) + (mid d x)^2 := by
        apply intervalIntegral.integral_congr
        intro y _
        dsimp only [mid]
        ring
      _ = _ := by rw [shiftQuad, add_comm (1/3 : ℝ)]
  have hl := exit_tail hd (show x-1 ≤ lo x from le_max_right _ _) (by
    intro hlt y hy
    simp only [lo, lt_max_iff, lt_self_iff_false, or_false] at hlt
    rw [lo, max_eq_left hlt.le] at hy
    unfold mid
    rw [abs_of_nonpos (by linarith [hy.2] : y-d/2 ≤ 0)]
    constructor <;> linarith [hy.1, hy.2, hx.1])
  have hr := exit_tail hd (show hi d x ≤ x+1 from min_le_right _ _) (by
    intro hlt y hy
    simp only [hi, min_lt_iff, lt_self_iff_false, or_false] at hlt
    rw [hi, min_eq_left hlt.le] at hy
    unfold mid
    rw [abs_of_nonneg (by linarith [hy.1] : 0 ≤ y-d/2)]
    constructor <;> linarith [hy.1, hy.2, hx.2])
  have hi' := (mid2_c d).intervalIntegrable (μ := volume)
  rw [← hfull, ← intervalIntegral.integral_add_adjacent_intervals
    (hi' (x-1) (lo x)) (hi' (lo x) (x+1)), ← intervalIntegral.integral_add_adjacent_intervals
    (hi' (lo x) (hi d x)) (hi' (hi d x) (x+1))]
  simp only [mass, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  constructor
  · linarith only [hl.1, hr.1]
  · linarith only [hl.2, hr.2]

#print axioms exit_test

end
end Slit
