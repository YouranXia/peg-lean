import Symbols

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

open Real

/-- Integrate the global quadratic lower bound for cosine. -/
theorem sinc_lower {t : ℝ} (ht : 0 < t) : 1 - t ^ 2 / 6 ≤ sin t / t := by
  have h : (∫ x in (0 : ℝ)..t, 1 - x ^ 2 / 2) ≤ ∫ x in (0 : ℝ)..t, cos x :=
    intervalIntegral.integral_mono_on ht.le
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (fun _ _ ↦ one_sub_sq_div_two_le_cos)
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div,
    integral_pow, integral_cos] at h
  norm_num at h
  rw [le_div_iff₀ ht]
  linarith only [h]

/-- The half-angle identity gives a quartic upper bound for cosine on [0, 2]. -/
theorem sinc_upper {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) :
    sin t / t ≤ 1 - t ^ 2 / 6 + t ^ 4 / 50 := by
  have h : (∫ x in (0 : ℝ)..t, cos x) ≤
      ∫ x in (0 : ℝ)..t, 1 - x ^ 2 / 2 + x ^ 4 / 16 := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo ht.le
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro x hx
    have hs := sin_gt_sub_cube (half_pos hx.1) (by linarith [hx.2])
    have hd := sin_sq_eq_half_sub (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hd
    linarith only [hd, mul_le_mul_of_nonneg_left hs.le hx.1.le, sq_nonneg (sin (x / 2) - x / 2)]
  rw [integral_cos, intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_div, integral_pow, integral_pow] at h
  norm_num at h
  rw [div_le_iff₀ ht]
  linarith only [h, pow_nonneg ht.le 5]

#print axioms sinc_lower
#print axioms sinc_upper

end
end Slit
