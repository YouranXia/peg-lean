import Moments
import TailRatios

open Filter Topology
set_option autoImplicit false
namespace Slit

/-- The squared distance to the midpoint contributes at most the squared width. -/
lemma moment2_bound {d : ℝ} (hd : 0 < d) (n : ℕ) :
    0 ≤ moment2 d n ∧ moment2 d n ≤ d^2 * denom n d := by
  unfold moment2 denom
  constructor
  · apply intervalIntegral.integral_nonneg hd.le
    intro x hx
    exact mul_nonneg (sq_nonneg _) (mass_pos n hd hx).le
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hd.le
      (((mid2_c d).mul (mass_c n d)).intervalIntegrable _ _)
      ((continuous_const.mul (mass_c n d)).intervalIntegrable _ _)
    intro x hx
    apply mul_le_mul_of_nonneg_right _ (mass_pos n hd hx).le
    unfold mid
    nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2), sq_nonneg d]

/-- For a fixed slit width the survival probability vanishes geometrically. -/
theorem Principal.surv_decay {d r : ℝ} {φ : ℝ → ℝ} (h : Principal d r φ) :
    Tendsto (fun n ↦ survival n d) atTop (𝓝 0) := by
  have hd := h.dp
  have hr := h.rp
  apply squeeze_zero (g := fun n ↦ 2 * r^n)
  · intro n
    exact div_nonneg (denom_pos n hd).le (by positivity)
  · intro n
    have hb := h.upper_z n
    unfold zMass at hb
    rw [mul_pow, div_le_iff₀ (by positivity)] at hb
    unfold survival
    rw [div_le_iff₀ (by positivity)]
    exact hb.trans_eq (by ring)
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le h.lt).const_mul (2 : ℝ)

/-- The second endpoint moment before conditioning vanishes at fixed width. -/
theorem Principal.moment_decay {d r : ℝ} {φ : ℝ → ℝ} (h : Principal d r φ) :
    Tendsto (fun n : ℕ ↦ moment2 d n / (d*2^n)) atTop (𝓝 0) := by
  have hd := h.dp
  apply squeeze_zero (g := fun n ↦ d^2 * survival n d)
  · intro n
    exact div_nonneg (moment2_bound hd n).1 (by positivity)
  · intro n
    unfold survival
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (moment2_bound hd n).2 (by positivity)
  · simpa only [mul_zero] using h.surv_decay.const_mul (d^2)

#print axioms moment2_bound
#print axioms Principal.surv_decay
#print axioms Principal.moment_decay
end Slit
