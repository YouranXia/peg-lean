import Iterate

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Reflecting a subinterval changes the sign of the integral of a midpoint-odd function. -/
private lemma odd_reflect_integral {d a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (ho : ∀ x ∈ Icc 0 d, f (d - x) = -f x) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ d) :
    (∫ y in d - b..d - a, f y) = -(∫ y in a..b, f y) := by
  have hc : Continuous (fun y ↦ f (d - y)) := hf.comp (continuous_const.sub continuous_id)
  rw [← intervalIntegral.integral_comp_sub_left f d, eq_neg_iff_add_eq_zero,
    ← intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  calc
    _ = ∫ _ in a..b, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      intro y hy
      dsimp only
      rw [ho y ⟨ha.trans hy.1, hy.2.trans hb⟩, neg_add_cancel]
    _ = 0 := by simp

/-- The slit kernel preserves oddness about the midpoint. -/
lemma smooth_odd {d : ℝ} (hd : 2 ≤ d) {f : ℝ → ℝ} (hf : Continuous f)
    (ho : ∀ x ∈ Icc 0 d, f (d - x) = -f x) :
    ∀ x ∈ Icc 0 d, smooth d f (d - x) = -smooth d f x := by
  intro x hx
  obtain ⟨hw, ha, hb⟩ := valid (by linarith) hx
  have hu : d - hi d x = lo (d - x) := by
    rcases le_total d (x + 1) with h | h
    · rw [hi, min_eq_left h, sub_self, lo, max_eq_left (by linarith)]
    · rw [hi, min_eq_right h, lo, max_eq_right (by linarith)]
      ring
  have hl : d - lo x = hi d (d - x) := by
    rcases le_total x 1 with h | h
    · rw [lo, max_eq_left (sub_nonpos.mpr h), sub_zero, hi, min_eq_left (by linarith)]
    · rw [lo, max_eq_right (sub_nonneg.mpr h), hi, min_eq_right (by linarith)]
      ring
  rw [smooth, ← hu, ← hl]
  exact odd_reflect_integral hf ho ha hw.le hb

/-- The slit kernel preserves nonnegativity on the upper half for midpoint-odd functions. -/
lemma smooth_half {d : ℝ} (hd : 2 ≤ d) {f : ℝ → ℝ} (hf : Continuous f)
    (ho : ∀ x ∈ Icc 0 d, f (d - x) = -f x) (hp : ∀ x ∈ Icc (d / 2) d, 0 ≤ f x) :
    ∀ x ∈ Icc (d / 2) d, 0 ≤ smooth d f x := by
  intro x hx
  have hx' : x ∈ Icc 0 d := ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨hw, ha, hb⟩ := valid (by linarith) hx'
  unfold smooth
  rcases le_total (d / 2) (lo x) with h | h
  · exact intervalIntegral.integral_nonneg hw.le fun y hy ↦
      hp y ⟨h.trans hy.1, hy.2.trans hb⟩
  have hm : d - lo x ≤ hi d x :=
    le_min (by linarith) (by linarith [hx.1, show x - 1 ≤ lo x from le_max_right _ _])
  have hz := odd_reflect_integral hf ho ha (show lo x ≤ d - lo x by linarith) (hm.trans hb)
  rw [sub_sub_cancel] at hz
  have hz' : (∫ y in lo x..d - lo x, f y) = 0 := by linarith only [hz]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (lo x) (d - lo x)) (hf.intervalIntegrable (d - lo x) (hi d x)),
    hz', zero_add]
  exact intervalIntegral.integral_nonneg hm fun y hy ↦
    hp y ⟨by linarith [hy.1], hy.2.trans hb⟩

#print axioms smooth_odd
#print axioms smooth_half

end
end Slit
