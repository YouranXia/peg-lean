import Iterate

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Lift a nonnegative eigenfunction of the squared average to one of the average. -/
theorem lift_square {d R : ℝ} {f : ℝ → ℝ} (hd : 0 < d) (hr : 1 ≤ R) (hf : Continuous f)
    (hn : ∀ x ∈ Icc 0 d, 0 ≤ f x)
    (he : ∀ x ∈ Icc 0 d, smooth d (smooth d f) x = R * f x)
    (hi : 1 ≤ ∫ x in (0 : ℝ)..d, f x) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x ∈ Icc 0 d, 0 ≤ g x) ∧
      (∀ x ∈ Icc 0 d, smooth d g x = Real.sqrt R * g x) ∧ ∃ y ∈ Icc 0 d, 0 < g y := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hs : Continuous (smooth d f) := avg_c d hf
  have hc : Continuous (fun x ↦ Real.sqrt R * f x) := continuous_const.mul hf
  have hs₀ : ∀ x ∈ Icc 0 d, 0 ≤ smooth d f x := by
    intro x hx
    obtain ⟨hab, ha, hb⟩ := valid hd hx
    exact intervalIntegral.integral_nonneg hab.le
      (fun y hy ↦ hn y ⟨ha.trans hy.1, hy.2.trans hb⟩)
  refine ⟨fun x ↦ smooth d f x + Real.sqrt R * f x, hs.add hc, ?_, ?_, ?_⟩
  · exact fun x hx ↦ add_nonneg (hs₀ x hx) (mul_nonneg (Real.sqrt_nonneg _) (hn x hx))
  · intro x hx
    change (∫ y in lo x..Slit.hi d x, smooth d f y + Real.sqrt R * f y) = _
    rw [intervalIntegral.integral_add (hs.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    change smooth d (smooth d f) x + Real.sqrt R * smooth d f x = _
    rw [he x hx, mul_add, ← mul_assoc (Real.sqrt R) (Real.sqrt R),
      Real.mul_self_sqrt hR.le, add_comm]
  · have hp : ∃ y ∈ Icc 0 d, 0 < f y := by
      by_contra! h
      have hneg := intervalIntegral.integral_nonneg (μ := volume) hd.le (f := fun y ↦ -f y)
        (fun y hy ↦ neg_nonneg.mpr (h y hy))
      rw [intervalIntegral.integral_neg, neg_nonneg] at hneg
      exact (not_lt_of_ge hneg) (zero_lt_one.trans_le hi)
    obtain ⟨y, hy, hfy⟩ := hp
    exact ⟨y, hy, add_pos_of_nonneg_of_pos (hs₀ y hy) (mul_pos (Real.sqrt_pos.2 hR) hfy)⟩

#print axioms lift_square
end
end Slit
