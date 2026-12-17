import TailRatios

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

def loss (n : ℕ) (d : ℝ) := survival n d - survival (n+1) d

variable {d : ℝ}
lemma mass_next_le (n : ℕ) (hd : 0 < d) : ∀ x ∈ Icc 0 d, mass (n+1) d x ≤ 2 * mass n d x := by
  induction n with
  | zero =>
    intro x _
    simp only [mass,intervalIntegral.integral_const,smul_eq_mul,mul_one]
    linarith [show x-1 ≤ lo x from le_max_right _ _, show hi d x ≤ x+1 from min_le_right _ _]
  | succ n ih =>
    intro x hx
    obtain ⟨hw,hl,hu⟩ := valid hd hx
    change (∫ y in lo x..hi d x, mass (n+1) d y) ≤ 2 * ∫ y in lo x..hi d x, mass n d y
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hw.le ((mass_c _ d).intervalIntegrable _ _)
      ((continuous_const.mul (mass_c _ d)).intervalIntegrable _ _)
      (fun y hy ↦ ih y ⟨hl.trans hy.1,hy.2.trans hu⟩)

lemma surv_pos (hd : 0 < d) (n : ℕ) : 0 < survival n d :=
  div_pos (denom_pos _ hd) (by positivity)

lemma surv_mono (hd : 0 < d) : Antitone (fun n ↦ survival n d) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold survival
  rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (denom_next hd n) (show 0 ≤ d*2^n by positivity)]

lemma surv_half (hd : 1 ≤ d) (n : ℕ) : survival n d ≤ 2*survival (n+1) d := by
  have hp : 0 < d := by linarith
  unfold survival
  rw [pow_succ,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (denom_up hd n) (show 0 ≤ d*2^n by positivity)]

lemma loss_nonneg (hd : 0 < d) (n : ℕ) : 0 ≤ loss n d :=
  sub_nonneg.mpr (surv_mono hd (Nat.le_succ n))

lemma loss_mono (hd : 0 < d) : Antitone (fun n ↦ loss n d) := by
  apply antitone_nat_of_succ_le
  intro n
  have h₁ : 0 ≤ 4*denom n d - 4*denom (n+1) d + denom (n+2) d := by
    let f := fun y ↦ 2*mass n d y - mass (n+1) d y
    let g := fun y ↦ 2 - mass 1 d y
    have he : 0 ≤ ∫ y in (0:ℝ)..d, f y * g y :=
      intervalIntegral.integral_nonneg hd.le fun y hy ↦
        mul_nonneg (sub_nonneg.mpr (mass_next_le n hd y hy))
          (sub_nonneg.mpr (by simpa only [mass,mul_one] using mass_next_le 0 hd y hy))
    have hf : Continuous f := (continuous_const.mul (mass_c n d)).sub (mass_c (n+1) d)
    unfold g at he
    simp_rw [mul_sub] at he
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;exact hf.mul continuous_const)
      (by apply Continuous.intervalIntegrable;exact hf.mul (mass_c 1 d)),intervalIntegral.integral_mul_const] at he
    unfold f at he
    simp_rw [sub_mul,mul_assoc] at he
    rw [intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable;exact continuous_const.mul (mass_c n d))
      ((mass_c (n+1) d).intervalIntegrable _ _),
      intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable;exact continuous_const.mul ((mass_c n d).mul (mass_c 1 d)))
      (by apply Continuous.intervalIntegrable;exact (mass_c (n+1) d).mul (mass_c 1 d)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      mass_pair hd, mass_pair hd] at he
    unfold denom at *
    linarith only [he]
  unfold loss survival
  rw [pow_succ _ (n+1),pow_succ]
  field_simp
  linarith only [h₁]

lemma surv_ratio (hd : 0 < d) (j : ℕ) :
    survival (2*(j+1)) d = ratio d j / 4 * survival (2*j) d := by
  have hj := denom_pos (2*j) hd
  unfold survival ratio
  rw [show 2*(j+1) = 2*j+2 by omega,pow_add]
  field_simp
  ring

lemma Principal.surv_repr {r : ℝ} {φ : ℝ → ℝ} (h : Principal d r φ) (n : ℕ) :
    survival n d = zMass d r n * r^n := by
  have hp := h.dp
  have hr := h.rp
  unfold survival zMass
  rw [mul_pow]
  field_simp

#print axioms loss_mono
#print axioms surv_ratio

end
end Slit
