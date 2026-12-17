import SineTest

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- The shifted sine is nonnegative on every full unit window, so truncation lowers its integral. -/
theorem sine_super {d x : ℝ} (hd : 0 < d) (hx : x ∈ Icc 0 d) :
    (∫ y in lo x..hi d x, Real.sin (Real.pi / (d + 2) * (y + 1))) ≤
      2 * (Real.sin (Real.pi / (d + 2)) / (Real.pi / (d + 2))) *
        Real.sin (Real.pi / (d + 2) * (x + 1)) := by
  let a := Real.pi / (d + 2)
  have hd' : 0 < d + 2 := by positivity
  have ha : 0 < a := div_pos Real.pi_pos hd'
  have had : a * (d + 2) = Real.pi := div_mul_cancel₀ _ hd'.ne'
  have hf : Continuous (fun y : ℝ ↦ Real.sin (a * (y + 1))) := by fun_prop
  calc
    _ ≤ ∫ y in x - 1..x + 1, Real.sin (a * (y + 1)) := by
      apply intervalIntegral.integral_mono_interval (le_max_right _ _) (valid hd hx).1.le
        (min_le_right _ _) _ (hf.intervalIntegrable _ _)
      refine (ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ ?_
      have hy₀ : 0 ≤ y + 1 := by linarith [hx.1, hy.1]
      have hy₁ : y + 1 ≤ d + 2 := by linarith [hx.2, hy.2]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ha.le hy₀)
        ((mul_le_mul_of_nonneg_left hy₁ ha.le).trans_eq had)
    _ = 2 * (Real.sin a / a) * Real.sin (a * (x + 1)) := by
      rw [intervalIntegral.integral_comp_add_right (fun z : ℝ ↦ Real.sin (a * z)) 1,
        show x - 1 + 1 = x + 1 - 1 by ring,
        intervalIntegral.integral_comp_mul_left Real.sin ha.ne', integral_sin, smul_eq_mul,
        mul_sub a (x + 1) 1, mul_add a (x + 1) 1, mul_one, Real.cos_sub, Real.cos_add]
      ring

#print axioms sine_super
end
end Slit
