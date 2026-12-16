import InsertionRate

set_option autoImplicit false
namespace Slit

/-- The one-step escape coefficient normalized by survival after the step. -/
theorem Principal.coefficient_step {d r : ℝ} {φ : ℝ → ℝ} (h : Principal d r φ) (m : ℕ) :
    |leadStep m d / denom (m+1) d - A/d^2| ≤ 300000*(1/d^3 + 1/((m:ℝ)+1)) := by
  have hd := h.dp
  have hs := surv_pos hd m
  have ht := surv_pos hd (m+1)
  let e := Real.pi^2/(6*d^2)
  have he : 0 ≤ e := by unfold e; positivity
  have hu : e ≤ 3/d^2 := by
    unfold e
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right piBounds.2 (sq_nonneg d), sq_nonneg d]
  have he₁ : 1+e ≤ 4 := by
    have hb : 3/d^2 ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [h.wide]
    linarith only [hu, hb]
  have he₂ : e^2 ≤ 9/d^3 := by
    calc
      _ ≤ (3/d^2)^2 := pow_le_pow_left₀ he hu 2
      _ = 9/d^3 * (1/d) := by ring
      _ ≤ 9/d^3 := mul_le_of_le_one_right (by positivity) (one_div_le_one_div_of_le
        (by norm_num : (0:ℝ) < 1) h.wide |>.trans (by norm_num))
  have hshift : loss m d - e*survival (m+1) d =
      (1+e)*(loss m d - e*survival m d) + e^2*survival m d := by
    unfold loss
    ring
  have herr : |loss m d - e*survival (m+1) d| ≤
      (4*(500/d^3 + 30000/((m:ℝ)+1)) + 9/d^3)*survival m d := by
    rw [hshift]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1+e by positivity),
      abs_of_nonneg (show 0 ≤ e^2*survival m d by positivity), add_mul (4*_),
      mul_assoc (4:ℝ)]
    exact add_le_add (mul_le_mul he₁ (h.sharp_loss m) (abs_nonneg _) (by norm_num))
      (mul_le_mul_of_nonneg_right he₂ hs.le)
  have hid : leadStep m d / denom (m+1) d - A/d^2 =
      4/15*(loss m d - e*survival (m+1) d) / survival (m+1) d := by
    have hp := denom_pos (m+1) hd
    rw [show A/d^2 = 4/15*e by unfold A e; ring]
    unfold leadStep loss survival
    rw [pow_succ]
    field_simp
  rw [hid, abs_div, abs_of_pos ht, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4/15),
    div_le_iff₀ ht]
  have hb := herr.trans (mul_le_mul_of_nonneg_left (surv_half h.wide m) (by positivity))
  apply (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4/15)).trans
  simp only [div_eq_mul_inv]
  linarith only [mul_nonneg (show 0 ≤ (d^3)⁻¹ by positivity) ht.le,
    mul_nonneg (show 0 ≤ ((m:ℝ)+1)⁻¹ by positivity) ht.le]

#print axioms Principal.coefficient_step

end Slit
