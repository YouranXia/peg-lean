import Model

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- A full turn averages out the cross terms in the squared planar displacement. -/
theorem angle_mean (a b r c : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((a + r * Real.cos θ) ^ 2 + (b + r * Real.sin θ) ^ 2 + c)) / (2 * Real.pi) =
      a ^ 2 + b ^ 2 + r ^ 2 + c := by
  have expand : (fun θ : ℝ ↦ (a + r * Real.cos θ) ^ 2 + (b + r * Real.sin θ) ^ 2 + c) =
      fun θ ↦ (a ^ 2 + b ^ 2 + r ^ 2 + c) +
        (2 * a * r * Real.cos θ + 2 * b * r * Real.sin θ) := by
    funext θ
    dsimp only
    rw [← one_mul (r ^ 2), ← Real.sin_sq_add_cos_sq θ]
    ring
  rw [expand, intervalIntegral.integral_add intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const,
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos,
    integral_sin]
  simp only [Real.sin_two_pi, Real.sin_zero, Real.cos_two_pi, Real.cos_zero, sub_self,
    sub_zero, smul_eq_mul, mul_zero, add_zero]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- A constant weight on the squared displacement factors through the azimuthal mean. -/
lemma angle_weighted (a b r c m : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      c + ((a + r * Real.cos θ) ^ 2 + (b + r * Real.sin θ) ^ 2) * m) / (2 * Real.pi) =
      c + (a ^ 2 + b ^ 2 + r ^ 2) * m := by
  have h := angle_mean a b r 0
  simp only [add_zero] at h
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, smul_eq_mul,
    sub_zero, add_div, mul_div_cancel_left₀ _ (by positivity), mul_div_right_comm, h]

#print axioms angle_weighted

end
end Slit
