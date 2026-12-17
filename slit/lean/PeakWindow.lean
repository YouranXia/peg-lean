import Rayleigh

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- On some unit interval the eigenfunction stays above a quarter of its value at `z`. -/
theorem Eigen.window_peak {d r : ℝ} {φ : ℝ → ℝ} (h : Eigen d r φ)
    (hp : ∀ x ∈ Icc 0 d, 0 < φ x) (hd : 1 ≤ d) {z : ℝ} (hz : z ∈ Icc 0 d) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ d ∧ 1 ≤ b - a ∧
      ∀ x ∈ Icc a b, φ z / 4 ≤ φ x := by
  have hz₀ := (valid h.dp hz).2.1
  have hzd := (valid h.dp hz).2.2
  have hl : lo z ≤ z := max_le hz.1 (by linarith)
  have hu : z ≤ hi d z := le_min hz.2 (by linarith)
  have hl' : z - 1 ≤ lo z := le_max_right _ _
  have hu' : hi d z ≤ z + 1 := min_le_right _ _
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (h.cont.intervalIntegrable (lo z) z (μ := volume))
    (h.cont.intervalIntegrable z (hi d z))
  rw [h.eqn z hz] at hsum
  have half : φ z / 2 ≤ (∫ y in lo z..z, φ y) ∨ φ z / 2 ≤ (∫ y in z..hi d z, φ y) := by
    have hb := mul_le_mul_of_nonneg_right h.half (hp z hz).le
    by_cases hc : φ z / 2 ≤ (∫ y in lo z..z, φ y)
    · exact Or.inl hc
    · exact Or.inr (by linarith only [hc, hb, hsum])
  have transfer (u v x : ℝ) (huv : u ≤ v) (hx : x ∈ Icc 0 d)
      (h₁ : lo x ≤ u) (h₂ : v ≤ hi d x) (hm : φ z / 2 ≤ ∫ y in u..v, φ y) :
      φ z / 4 ≤ φ x := by
    obtain ⟨_, ha, hb⟩ := valid h.dp hx
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (lo x) (hi d x))] φ := by
      apply (ae_restrict_iff' measurableSet_Ioc).2
      exact ae_of_all _ fun y hy ↦ (hp y ⟨ha.trans hy.1.le, hy.2.trans hb⟩).le
    have he := hm.trans (intervalIntegral.integral_mono_interval h₁ huv h₂ hnn
      (h.cont.intervalIntegrable _ _))
    rw [h.eqn x hx] at he
    linarith only [he, mul_le_mul_of_nonneg_right (h.strict hp hd).le (hp x hx).le]
  rcases half with hm | hm
  · have hb : lo z + 1 ≤ d := by
      have hbd : lo z ≤ d - 1 := max_le (by linarith) (by linarith [hz.2])
      linarith only [hbd]
    refine ⟨lo z, lo z + 1, hz₀, by linarith, hb, by linarith, ?_⟩
    intro x hx
    exact transfer (lo z) z x hl ⟨hz₀.trans hx.1, hx.2.trans hb⟩
      (max_le hz₀ (by linarith [hx.2])) (le_min hz.2 (by linarith [hx.1])) hm
  · have ha : 0 ≤ hi d z - 1 := sub_nonneg.mpr (le_min hd (by linarith [hz.1]))
    refine ⟨hi d z - 1, hi d z, ha, by linarith, hzd, by linarith, ?_⟩
    intro x hx
    exact transfer z (hi d z) x hu ⟨ha.trans hx.1, hx.2.trans hzd⟩
      (max_le hz.1 (by linarith [hx.2])) (le_min hzd (by linarith [hx.1])) hm

#print axioms Eigen.window_peak
end
end Slit
