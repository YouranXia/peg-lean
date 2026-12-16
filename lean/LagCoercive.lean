import BoxFourth

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

theorem lag_coercive {C : ℝ → ℝ} (hc : Continuous C)
    (hm : ∀ s t : ℝ, 0 ≤ s → s ≤ t → C t ≤ C s) :
    (C (1/4)-C (1/2))/16 ≤ ∫ t in (0:ℝ)..1, (1/3-t^2)*C t := by
  let a : ℝ := Real.sqrt (1/3)
  have ha : a^2 = 1/3 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 1/2 ≤ a := by nlinarith
  let F := fun t : ℝ ↦ (1/3-t^2)*(C t-C a)
  have hf : Continuous F := by unfold F;fun_prop
  have hp : ∀ t : ℝ, 0 ≤ t → 0 ≤ F t := by
    intro t ht
    rcases le_total t a with h|h
    · exact mul_nonneg (by nlinarith) (sub_nonneg.mpr (hm t a ht h))
    · exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (sub_nonpos.mpr (hm a t hn h))
  have hz : (∫ t in (0:ℝ)..1, 1/3-t^2) = 0 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const,
      smul_eq_mul,integral_pow]
    norm_num
  have he : (∫ t in (0:ℝ)..1, F t) = ∫ t in (0:ℝ)..1, (1/3-t^2)*C t := by
    unfold F
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop)
      (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_mul_const,hz]
    ring
  rw [← he]
  have ht : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] F := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    exact ae_of_all _ (fun x hx ↦ hp x hx.1.le)
  apply le_trans _ (intervalIntegral.integral_mono_interval (le_refl (0:ℝ))
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 ≤ 1) ht (hf.intervalIntegrable _ _))
  calc
    _ = ∫ _ in (0:ℝ)..1/4, (1/4)*(C (1/4)-C (1/2)) := by
      rw [intervalIntegral.integral_const,smul_eq_mul]; ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (hf.intervalIntegrable _ _)
      intro t ht'
      exact mul_le_mul (by nlinarith [ht'.1,ht'.2])
        (sub_le_sub (hm t _ ht'.1 ht'.2) (hm _ _ (by norm_num) hb))
        (sub_nonneg.mpr (hm _ _ (by norm_num) (by norm_num))) (by nlinarith [ht'.1,ht'.2])

#print axioms lag_coercive

end
end Slit
