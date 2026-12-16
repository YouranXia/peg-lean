import Model

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- The moving interval has length at most two, giving a uniform square bound. -/
lemma average_square {d x : ℝ} (hd : 0 < d) (hx : x ∈ Icc 0 d) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∫ y in lo x..hi d x, f y)^2 ≤ 2 * (∫ y in (0 : ℝ)..d, (f y)^2) := by
  obtain ⟨hw, hl, hr⟩ := valid hd hx
  have hlen : hi d x - lo x ≤ 2 := by
    unfold hi lo
    linarith only [min_le_right d (x + 1), le_max_right (0 : ℝ) (x - 1)]
  let a := ∫ y in lo x..hi d x, f y
  have hsq : Continuous (fun y ↦ (f y)^2) := hf.pow 2
  have hcomp : (∫ y in lo x..hi d x, a * f y) ≤
      ∫ y in lo x..hi d x, (f y)^2 + (a / 2)^2 := by
    apply intervalIntegral.integral_mono_on hw.le
    · exact (continuous_const.mul hf).intervalIntegrable _ _
    · exact (hsq.add continuous_const).intervalIntegrable _ _
    · intro y _
      nlinarith only [sq_nonneg (f y - a / 2)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hsq.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hcomp
  have hsub : (∫ y in lo x..hi d x, (f y)^2) ≤ ∫ y in (0 : ℝ)..d, (f y)^2 :=
    intervalIntegral.integral_mono_interval hl hw.le hr (ae_of_all _ fun y ↦ sq_nonneg (f y))
      (hsq.intervalIntegrable _ _)
  change a * a ≤ _ at hcomp
  change a ^ 2 ≤ _
  linarith only [hcomp, hsub, mul_le_mul_of_nonneg_right hlen (sq_nonneg (a / 2))]

#print axioms average_square

end
end Slit
