import NormalMass

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- In the first half-unit each path has escape probability at least one quarter. -/
theorem Principal.edge_le {d r : ℝ} {φ : ℝ → ℝ} (h : Principal d r φ) (n : ℕ) :
    density d r n 0 ≤ 8 * flow d r n := by
  have hd := h.dp
  have hr := h.rp
  have hhalf : (1 : ℝ) / 2 ≤ d := by linarith only [h.wide]
  let f : ℝ → ℝ := fun x ↦ density d r n x * (1 - mass 1 d x / 2)
  have hc : Continuous f :=
    (density_c d r n).mul (continuous_const.sub ((mass_c 1 d).div_const 2))
  have hflow : (∫ x in (0 : ℝ)..d, f x) = flow d r n := by
    have hm : Continuous (fun x ↦ mass n d x * mass 1 d x / 2) :=
      ((mass_c n d).mul (mass_c 1 d)).div_const 2
    rw [flow, ← mass_pair hd n 1, denom, ← intervalIntegral.integral_div,
      ← intervalIntegral.integral_sub ((mass_c n d).intervalIntegrable _ _)
        (hm.intervalIntegrable _ _),
      ← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [f, density]
    ring
  have hsub : (∫ x in (0 : ℝ)..1/2, f x) ≤ ∫ x in (0 : ℝ)..d, f x := by
    apply intervalIntegral.integral_mono_interval le_rfl (by norm_num) hhalf _
      (hc.intervalIntegrable _ _)
    refine (ae_restrict_mem measurableSet_Ioc).mono ?_
    intro x hx
    have hx' : x ∈ Icc 0 d := ⟨hx.1.le, hx.2⟩
    have h1 : mass 1 d x ≤ 2 := by
      simpa only [mass, mul_one] using mass_next_le 0 hd x hx'
    exact mul_nonneg (h.density_pos n hx').le (by linarith only [h1])
  have hstrip : (∫ _ in (0 : ℝ)..1/2, density d r n 0 * (1/4)) ≤
      ∫ x in (0 : ℝ)..1/2, f x := by
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hc.intervalIntegrable _ _)
    intro x hx
    have hx' : x ∈ Icc 0 d := ⟨hx.1, hx.2.trans hhalf⟩
    have hz : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
    have hcmp := cutMass_order hd n (x := x) (y := 0) (by
      rw [zero_sub, abs_neg, abs_of_pos (half_pos hd)]
      exact abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx'.2]⟩)
    rw [cutMass, indicator_of_mem hz, indicator_of_mem hx'] at hcmp
    have hm : 1/4 ≤ 1 - mass 1 d x / 2 := by
      simp only [mass, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      linarith only [hx.2, show 0 ≤ lo x from le_max_left _ _,
        show hi d x ≤ x + 1 from min_le_right _ _]
    exact mul_le_mul (div_le_div_of_nonneg_right hcmp (by positivity)) hm
      (by norm_num) (h.density_pos n hx').le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hstrip
  linarith only [hstrip, hsub, hflow]

#print axioms Principal.edge_le

end
end Slit
