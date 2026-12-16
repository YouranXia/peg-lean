import Exit

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Comparing every value with the central half gives a lower bound on the squared mean. -/
theorem Eigen.overlap_of_central {d r : ℝ} {φ : ℝ → ℝ} (h : Eigen d r φ)
    (hp : ∀ x ∈ Icc 0 d, 0 < φ x)
    (hc : ∀ z ∈ Icc 0 d, ∀ x ∈ Icc (d/4) (3*d/4), φ z/64 ≤ φ x) :
    1/128 ≤ (avg d φ)^2 := by
  have hd := h.dp
  have hm : avg d φ * d = ∫ x in (0 : ℝ)..d, φ x := div_mul_cancel₀ _ hd.ne'
  have hab : d/4 ≤ 3*d/4 := by linarith
  have hsub : (∫ x in d/4..3*d/4, φ x) ≤ ∫ x in (0 : ℝ)..d, φ x := by
    apply intervalIntegral.integral_mono_interval (by linarith) hab (by linarith) _
      (h.cont.intervalIntegrable _ _)
    exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
      (hp x ⟨hx.1.le, hx.2⟩).le
  have hbound (z : ℝ) (hz : z ∈ Icc 0 d) : φ z ≤ 128 * avg d φ := by
    have hi : (∫ _ in d/4..3*d/4, φ z/64) ≤ ∫ x in d/4..3*d/4, φ x :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (h.cont.intervalIntegrable _ _) (hc z hz)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi
    apply le_of_mul_le_mul_right _ hd
    rw [mul_assoc, hm]
    linarith only [hi, hsub]
  have hs : d ≤ 128 * avg d φ * (avg d φ * d) := by
    rw [hm, ← intervalIntegral.integral_const_mul]
    calc
      d = ∫ x in (0 : ℝ)..d, φ x * φ x := h.unit.symm
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on hd.le ((h.cont.mul h.cont).intervalIntegrable _ _)
          ((continuous_const.mul h.cont).intervalIntegrable _ _)
        exact fun x hx ↦ mul_le_mul_of_nonneg_right (hbound x hx) (hp x hx).le
  apply le_of_mul_le_mul_right _ hd
  linarith only [hs]

#print axioms Eigen.overlap_of_central

end
end Slit
