import NormalMass

set_option autoImplicit false
namespace Slit
noncomputable section

namespace Principal
variable {d r : ℝ} {φ : ℝ → ℝ} (h : Principal d r φ)
include h

/-- The escape integral is the one-step survival loss in the principal scaling. -/
lemma flow_eq_loss (n : ℕ) : flow d r n = d * loss n d / r ^ n := by
  have hd := h.dp
  have hr := h.rp
  unfold flow loss survival
  rw [mul_pow, pow_succ]
  field_simp

/-- Uniform lower bound on the scaled escape integral. -/
lemma flow_lower (n : ℕ) : 1 / (10240 * d) ≤ flow d r n := by
  have hd := h.dp
  have hr := h.rp
  have hz := mul_le_mul_of_nonneg_right (h.lower_z n) (pow_pos hr n).le
  rw [← h.surv_repr n] at hz
  rw [h.flow_eq_loss, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hz, h.surv_by_loss n]

/-- Separate the width and time contributions to the scaled escape integral. -/
lemma flow_upper (n : ℕ) :
    flow d r n ≤ 150 * (1 / d) + 60000 * (d / ((n : ℝ) + 1)) := by
  have hd := h.dp
  have hr := h.rp
  have he : 1 - r + 48 * (1 - r) ^ 2 ≤ 75 * (1 / d) ^ 2 := by
    have hh : 1 - r ≤ 1 / 2 := by linarith only [h.half]
    linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h.lt.le), h.energy_range.2]
  have hs : survival n d ≤ 2 * r ^ n := by
    rw [h.surv_repr]
    exact mul_le_mul_of_nonneg_right (h.upper_z n) (pow_pos hr n).le
  rw [h.flow_eq_loss, div_le_iff₀ (pow_pos hr n)]
  calc
    _ ≤ d * ((75 * (1 / d) ^ 2 + 30000 / ((n : ℝ) + 1)) * (2 * r ^ n)) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      exact (h.loss_upper n).trans
        (mul_le_mul (add_le_add he le_rfl) hs (surv_pos hd n).le (by positivity))
    _ = _ := by
      field_simp
      ring

/-- Joint bound for the escape integral, its preceding step and the initial term. -/
theorem budget_le (n : ℕ) :
    budget d r n ≤ 200000 * (1 / d + d / ((n : ℝ) + 1)) := by
  have hd := h.dp
  have hb : d / (((n - 1 : ℕ) : ℝ) + 1) ≤ 2 * (d / ((n : ℝ) + 1)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hi : (n : ℝ) + 1 ≤ 2 * (((n - 1 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (show n + 1 ≤ 2 * (n - 1 + 1) by omega)
    linarith only [mul_le_mul_of_nonneg_left hi hd.le]
  have hz : (if n = 0 then (1 : ℝ) else 0) ≤ d / ((n : ℝ) + 1) := by
    split
    · subst n
      simpa using h.wide
    · positivity
  unfold budget
  linarith only [h.flow_upper n, h.flow_upper (n - 1), hb, hz,
    show 0 ≤ 1 / d by positivity, show 0 ≤ d / ((n : ℝ) + 1) by positivity]

end Principal

#print axioms Principal.flow_eq_loss
#print axioms Principal.flow_lower
#print axioms Principal.flow_upper
#print axioms Principal.budget_le

end
end Slit
