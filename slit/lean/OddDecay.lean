import OddPower
import OddIterate

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

variable {d r : ℝ} {φ : ℝ → ℝ}

lemma cross_bound (hd : 16 ≤ d) (n : ℕ) :
    |cross d n| ≤ d*((2*oddRate d)^n*d^3) := by
  have hp : 0 < d := by linarith
  have hr := oddRate_pos hd
  have hf : Continuous (fun x ↦ mid d x * evolve d (mid d) n x) :=
    (mid_c d).mul (evolve_c d (mid_c d) n)
  unfold cross
  apply (intervalIntegral.abs_integral_le_integral_abs hp.le).trans
  calc
    _ ≤ ∫ _ in (0:ℝ)..d, (2*oddRate d)^n*d^3 := by
      apply intervalIntegral.integral_mono_on hp.le (hf.abs.intervalIntegrable _ _)
        intervalIntegrable_const
      intro x hx
      rw [abs_mul]
      have hl : |mid d x| ≤ d := by
        unfold mid;rw [abs_le];constructor <;> linarith [hx.1,hx.2]
      exact (mul_le_mul hl (odd_iterate (by linarith : 2 ≤ d) n x hx) (abs_nonneg _) hp.le).trans_eq
        (by ring)
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]

theorem Principal.cross_rate (h : Principal d r φ) (hd : 16 ≤ d) (n : ℕ) :
    |cross d n| ≤ 1024*d^5/((n:ℝ)+1)*denom n d := by
  have hp := h.dp
  have hr := h.rp
  have h₁ : d*(2*r)^n ≤ 256*denom n d := by
    have h₂ := h.lower_z n
    unfold zMass at h₂
    rw [le_div_iff₀ (by positivity)] at h₂
    linarith only [h₂]
  refine (cross_bound hd n).trans ?_
  calc
    _ = d*(2*r)^n * (oddRate d/r)^n * d^3 := by
      rw [mul_assoc d ((2*r)^n),← mul_pow,show 2*r*(oddRate d/r) = 2*oddRate d by field_simp]
      ring
    _ ≤ 256*denom n d * (4*d^2/((n:ℝ)+1))*d^3 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul h₁ (h.odd_power hd n) (by have := oddRate_pos hd; positivity)
          (by have := denom_pos n hp; positivity)) (by positivity)
    _ = _ := by ring

#print axioms Principal.cross_rate

end
end Slit
