import Smoothing

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- The quadratic moment strictly dominates twice the squared distance to the left edge. -/
lemma left_square {d x : ℝ} (hx : 0 ≤ x) (hb : x + 1 ≤ d) :
    2 * x ^ 2 < ∫ y in lo x..hi d x, y ^ 2 := by
  rw [integral_pow, hi, min_eq_right hb, lo]
  rcases le_total x 1 with h | h
  · rw [max_eq_left (sub_nonpos.mpr h)]
    have hc : (1 - x) ^ 3 ≤ (1 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) 3
    norm_num
    linarith only [hc]
  · rw [max_eq_right (sub_nonneg.mpr h)]
    norm_num
    linarith

/-- Reflection gives the corresponding quadratic moment bound at the right edge. -/
lemma right_square {d x : ℝ} (hx : x ≤ d) (hb : 1 ≤ x) :
    2 * (d - x) ^ 2 < ∫ y in lo x..hi d x, (d - y) ^ 2 := by
  have hu : d - hi d x = lo (d - x) := by
    rcases le_total d (x + 1) with h | h
    · rw [hi, min_eq_left h, sub_self, lo, max_eq_left (by linarith)]
    · rw [hi, min_eq_right h, lo, max_eq_right (by linarith)]
      ring
  have hl : d - lo x = hi d (d - x) := by
    rw [lo, max_eq_right (sub_nonneg.mpr hb), hi, min_eq_right (by linarith)]
    ring
  rw [intervalIntegral.integral_comp_sub_left (fun y : ℝ ↦ y ^ 2) d, hu, hl]
  exact left_square (sub_nonneg.mpr hx) (by linarith)

#print axioms left_square
#print axioms right_square

end
end Slit
