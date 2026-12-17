import BudgetBound

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Only the two unit strips at the ends of the slit contribute to escape. -/
private lemma loss_le_ends {d : ℝ} (hw : 1 ≤ d) (n : ℕ) :
    denom n d - denom (n + 1) d / 2 ≤ mass (n + 1) d 0 + mass (n + 1) d d := by
  have hd : 0 < d := zero_lt_one.trans_le hw
  let f : ℝ → ℝ := fun y ↦ mass n d y - mass n d y * mass 1 d y / 2
  have hc : Continuous f := (mass_c n d).sub (((mass_c n d).mul (mass_c 1 d)).div_const 2)
  have hf : (∫ y in (0 : ℝ)..d, f y) = denom n d - denom (n + 1) d / 2 := by
    have hm : Continuous (fun y ↦ mass n d y * mass 1 d y / 2) :=
      ((mass_c n d).mul (mass_c 1 d)).div_const 2
    unfold f
    rw [intervalIntegral.integral_sub ((mass_c n d).intervalIntegrable _ _)
      (hm.intervalIntegrable _ _), intervalIntegral.integral_div, mass_pair hd n 1]
    rfl
  have hstrip (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ d) :
      (∫ y in a..b, f y) ≤ ∫ y in a..b, mass n d y := by
    apply intervalIntegral.integral_mono_on hab (hc.intervalIntegrable _ _)
      ((mass_c n d).intervalIntegrable _ _)
    intro y hy
    have hy' : y ∈ Icc 0 d := ⟨ha.trans hy.1, hy.2.trans hb⟩
    exact sub_le_self _ (div_nonneg (mul_nonneg (mass_pos n hd hy').le
      (mass_pos 1 hd hy').le) (by norm_num))
  have hmid : (∫ y in (1 : ℝ)..d - 1, f y) ≤ 0 := by
    rcases le_total 1 (d - 1) with h | h
    · rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg h
      intro y hy
      have hm : mass 1 d y = 2 := by
        simp only [mass, intervalIntegral.integral_const, smul_eq_mul, mul_one, lo, hi,
          max_eq_right (sub_nonneg.mpr hy.1), min_eq_right (le_sub_iff_add_le.mp hy.2)]
        ring
      unfold f
      rw [hm]
      linarith
    · rw [intervalIntegral.integral_symm, neg_nonpos]
      apply intervalIntegral.integral_nonneg h
      intro y hy
      have hy' : y ∈ Icc 0 d := ⟨(sub_nonneg.mpr hw).trans hy.1, hy.2.trans hw⟩
      have hm : mass 1 d y ≤ 2 := by
        simpa only [mass, mul_one] using mass_next_le 0 hd y hy'
      unfold f
      linarith only [mul_le_mul_of_nonneg_left hm (mass_pos n hd hy').le]
  have hu : d - 1 ≤ d := sub_le_self _ zero_le_one
  rw [← hf, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 d),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 1 (d - 1)) (hc.intervalIntegrable (d - 1) d)]
  simp only [mass, lo, hi, zero_add, max_eq_right (sub_nonneg.mpr hw), min_eq_right hw,
    min_eq_left (le_add_of_nonneg_right zero_le_one), max_eq_left (sub_nonpos.mpr zero_le_one)]
  linarith only [hmid, hstrip 0 1 le_rfl zero_le_one hw, hstrip (d - 1) d
    (sub_nonneg.mpr hw) hu le_rfl]

/-- At every height the path mass dominates a fixed fraction of the principal scale. -/
theorem Principal.mass_floor {d r : ℝ} {φ : ℝ → ℝ} (h : Principal d r φ) (n : ℕ) :
    ∀ x ∈ Icc 0 d, (2 * r) ^ n / (40960 * d) ≤ mass n d x := by
  intro x hx
  have hd := h.dp
  have hr := h.rp
  have hcmp (y : ℝ) (hy : y ∈ Icc 0 d) (he : |y - d / 2| = d / 2) :
      mass (n + 1) d y ≤ 2 * mass n d x := by
    have ho := cutMass_order hd n (x := x) (y := y) (by
      rw [he]
      exact abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩)
    rw [cutMass, indicator_of_mem hy, indicator_of_mem hx] at ho
    exact (mass_next_le n hd y hy).trans (mul_le_mul_of_nonneg_left ho (by norm_num))
  have hzero := hcmp 0 ⟨le_rfl, hd.le⟩ (by rw [zero_sub, abs_neg, abs_of_pos (half_pos hd)])
  have hend := hcmp d ⟨hd.le, le_rfl⟩ (by rw [sub_half, abs_of_pos (half_pos hd)])
  have hlo := h.flow_lower n
  rw [flow, le_div_iff₀ (by positivity)] at hlo
  calc
    _ = 1 / (10240 * d) * (2 * r) ^ n / 4 := by ring
    _ ≤ _ := by linarith only [hlo, loss_le_ends h.wide n, hzero, hend]

#print axioms Principal.mass_floor

end
end Slit
