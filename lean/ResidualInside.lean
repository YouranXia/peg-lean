import NormalMass

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

variable {d r : ℝ} {φ : ℝ → ℝ}

/-- On the slit the residual is the difference of two continuous functions. -/
lemma inner_defect_c (d r : ℝ) (n : ℕ) :
    ContinuousOn (defect d (density d r n)) (Icc 0 d) := by
  have hc := density_c d r n
  apply (hc.sub (box_clip_c d hc)).continuousOn.congr
  intro x hx
  rw [defect, clip, indicator_of_mem hx]

/-- Each later residual is controlled by the full integral of the preceding one. -/
lemma Principal.inner_defect_le (h : Principal d r φ) (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 d) :
    defect d (density d r n) x ≤ budget d r n := by
  cases n with
  | zero =>
    rw [defect, mean_density h.dp hx, clip, indicator_of_mem hx, density]
    simp only [show mass 0 d x = 1 from rfl, pow_zero, div_one, budget, Nat.zero_sub, if_true]
    linarith only [mass_pos 1 h.dp hx, h.flow_nn 0]
  | succ n =>
    obtain ⟨hw, ha, hb⟩ := valid h.dp hx
    have hstep : (∫ y in lo x..hi d x, defect d (density d r n) y) =
        defect d (density d r (n + 1)) x * (2 * r) := by
      calc
        _ = ∫ y in lo x..hi d x, density d r n y - mass (n + 1) d y / (2 * r)^n / 2 := by
          apply intervalIntegral.integral_congr
          intro y hy
          rw [uIcc_of_le hw.le] at hy
          have hy' := Icc_subset_Icc ha hb hy
          rw [defect, mean_density h.dp hy', clip, indicator_of_mem hy']
        _ = _ := by
          rw [intervalIntegral.integral_sub ((density_c _ _ _).intervalIntegrable _ _)
            ((((mass_c _ _).div_const _).div_const _).intervalIntegrable _ _),
            defect, mean_density h.dp hx, clip, indicator_of_mem hx]
          unfold density
          rw [intervalIntegral.integral_div, intervalIntegral.integral_div,
            intervalIntegral.integral_div, pow_succ]
          change mass (n + 1) d x / (2 * r)^n - mass (n + 1 + 1) d x / (2 * r)^n / 2 = _
          have hr := h.rp
          field_simp
    calc
      _ ≤ defect d (density d r (n + 1)) x * (2 * r) :=
        le_mul_of_one_le_right (h.defect_nonneg _ hx) (by linarith only [h.half])
      _ ≤ flow d r n := by
        rw [← hstep, ← h.flow_int]
        apply intervalIntegral.integral_mono_interval ha hw.le hb _
          ((inner_defect_c d r n).intervalIntegrable_of_Icc h.dp.le)
        exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hy ↦
          h.defect_nonneg n ⟨hy.1.le, hy.2⟩
      _ ≤ budget d r (n + 1) := by
        simp only [budget, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, add_zero]
        exact le_add_of_nonneg_left (h.flow_nn _)

/-- The interior squared residual is bounded by the square of the mass budget. -/
theorem Principal.inner_energy (h : Principal d r φ) (n : ℕ) :
    (∫ x in (0 : ℝ)..d, (defect d (density d r n) x)^2) ≤ (budget d r n)^2 := by
  have hc := inner_defect_c d r n
  calc
    _ ≤ ∫ x in (0 : ℝ)..d, defect d (density d r n) x * budget d r n := by
      apply intervalIntegral.integral_mono_on h.dp.le
        ((hc.pow 2).intervalIntegrable_of_Icc h.dp.le)
        ((hc.mul continuousOn_const).intervalIntegrable_of_Icc h.dp.le)
      intro x hx
      rw [sq]
      exact mul_le_mul_of_nonneg_left (h.inner_defect_le n hx) (h.defect_nonneg n hx)
    _ ≤ _ := by
      rw [intervalIntegral.integral_mul_const, h.flow_int, sq]
      apply mul_le_mul_of_nonneg_right _ (h.budget_nn n)
      unfold budget
      exact le_trans (le_add_of_nonneg_right (h.flow_nn _))
        (le_add_of_nonneg_right (by split <;> norm_num))

#print axioms Principal.inner_energy

end
end Slit
