import Exit

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Mass discarded in the step following the first `n` steps. -/
private lemma finite_lost_one {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (∫ x in (0:ℝ)..d, mass n d x * lostOne d x) = 2 * denom n d - denom (n+1) d := by
  have hc := mass_c n d
  have h₁ : Continuous (fun x ↦ 2 * mass n d x) := continuous_const.mul hc
  have h₂ : Continuous (fun x ↦ mass n d x * mass 1 d x) := hc.mul (mass_c 1 d)
  rw [← mass_pair hd n 1, denom, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [lostOne]
  ring

/-- Integrating the discarded squared distance gives the finite-step moment deficit. -/
private lemma finite_lost_sq {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (∫ x in (0:ℝ)..d, mass n d x * lostSq d x) =
      2 * (moment2 d n + denom n d / 3) - moment2 d (n+1) := by
  have hc := mass_c n d
  have hf : Continuous (fun x ↦ (mid d x)^2 * mass n d x) := (mid2_c d).mul hc
  have hg : Continuous (fun x ↦ mass n d x / 3) := hc.div_const 3
  have h₁ : Continuous (fun x ↦ 2 * ((mid d x)^2 * mass n d x + mass n d x / 3)) :=
    continuous_const.mul (hf.add hg)
  have h₂ : Continuous (fun x ↦ mass n d x * ∫ y in lo x..hi d x, (mid d y)^2) :=
    hc.mul (avg_c d (mid2_c d))
  have hr := reversal hd (mid2_c d) 1 n
  rw [Nat.add_comm 1 n] at hr
  have hstep : (∫ x in (0:ℝ)..d, mass n d x * ∫ y in lo x..hi d x, (mid d y)^2) =
      moment2 d (n+1) := hr
  rw [← hstep, moment2, denom, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [lostSq]
  ring

/-- The finite-step second moment loss lies between the two exit-radius bounds. -/
theorem finite_exit {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (d/2)^2 * (2 * denom n d - denom (n+1) d) ≤
      2 * (moment2 d n + denom n d / 3) - moment2 d (n+1) ∧
    2 * (moment2 d n + denom n d / 3) - moment2 d (n+1) ≤
      (d/2+1)^2 * (2 * denom n d - denom (n+1) d) := by
  have hs := (mass_c n d).mul (lostSq_c d)
  have hl : ∀ a : ℝ, Continuous (fun x ↦ a * (mass n d x * lostOne d x)) :=
    fun _ ↦ continuous_const.mul ((mass_c n d).mul (lostOne_c d))
  rw [← finite_lost_one hd n, ← finite_lost_sq hd n, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_mono_on hd.le ((hl _).intervalIntegrable _ _)
      (hs.intervalIntegrable _ _)
    intro x hx
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (exit_test hd hx).1 (mass_pos n hd hx).le
  · apply intervalIntegral.integral_mono_on hd.le (hs.intervalIntegrable _ _)
      ((hl _).intervalIntegrable _ _)
    intro x hx
    rw [mul_left_comm ((d/2+1)^2)]
    exact mul_le_mul_of_nonneg_left (exit_test hd hx).2 (mass_pos n hd hx).le

#print axioms finite_exit
end
end Slit
