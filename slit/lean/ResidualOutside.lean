import NormalMass

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Beyond either end of the slit the box average is bounded by the boundary density. -/
theorem Principal.outside_mean {d r : ℝ} {φ : ℝ → ℝ} (h : Principal d r φ) (n : ℕ)
    {x : ℝ} (hx : x ≤ 0 ∨ d ≤ x) :
    0 ≤ boxMean (clip d (density d r n)) x ∧
    boxMean (clip d (density d r n)) x ≤ density d r n 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, h.dp.le⟩
  by_cases hs : x ∈ Icc (-1) (d + 1)
  · have hw : lo x ≤ hi d x := by
      exact max_le (le_min h.dp.le (by linarith [hs.1]))
        (le_min (by linarith [hs.2]) (by linarith))
    rw [box_clip, max_eq_right hw]
    constructor
    · apply div_nonneg _ (by norm_num)
      apply intervalIntegral.integral_nonneg hw
      intro y hy
      exact (h.density_pos n ⟨(le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩).le
    obtain ⟨a, ha, hl, hr, he⟩ : ∃ a ∈ Icc 0 d, lo a ≤ lo x ∧ hi d x ≤ hi d a ∧
        |0 - d / 2| ≤ |a - d / 2| := by
      rcases hx with hx | hx
      · refine ⟨0, h0, ?_, min_le_min le_rfl (by linarith), le_rfl⟩
        exact max_le (le_max_left _ _) (le_trans (by norm_num : (0 : ℝ) - 1 ≤ 0)
          (le_max_left _ _))
      · refine ⟨d, ⟨h.dp.le, le_rfl⟩, max_le_max le_rfl (by linarith), ?_, ?_⟩
        · exact le_min (min_le_left _ _) ((min_le_left _ _).trans (by linarith))
        · rw [show d - d / 2 = -(0 - d / 2) by ring, abs_neg]
    have hb : boxMean (clip d (density d r n)) a ≤ density d r n a := by
      simpa only [defect, clip, indicator_of_mem ha, sub_nonneg] using h.defect_nonneg n ha
    have hm := cutMass_order h.dp n he
    simp only [cutMass, indicator_of_mem ha, indicator_of_mem h0] at hm
    have hp := h.rp
    refine le_trans ?_ (hb.trans (div_le_div_of_nonneg_right hm (by positivity)))
    rw [boxMean_eq h.dp ha]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply intervalIntegral.integral_mono_interval hl hw hr _
      ((density_c d r n).intervalIntegrable _ _)
    exact (ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦
      (h.density_pos n ⟨(le_max_left _ _).trans hy.1.le, hy.2.trans (min_le_left _ _)⟩).le
  · rw [box_clip_zero d _ hs]
    exact ⟨le_rfl, (h.density_pos n h0).le⟩

#print axioms Principal.outside_mean

end
end Slit
