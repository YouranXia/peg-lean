import Eigen

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- A nonnegative continuous eigenfunction that is positive somewhere is positive everywhere
on the closed slit. -/
theorem positive_eigen {d R : ℝ} {f : ℝ → ℝ} (hd : 0 < d) (hf : Continuous f)
    (hn : ∀ x ∈ Icc 0 d, 0 ≤ f x)
    (he : ∀ x ∈ Icc 0 d, (∫ y in lo x..hi d x, f y) = R * f x)
    (hex : ∃ y ∈ Icc 0 d, 0 < f y) : ∀ x ∈ Icc 0 d, 0 < f x := by
  have step (x z : ℝ) (hx : x ∈ Icc 0 d) (hz : z ∈ Icc 0 d)
      (hl : x - 1 ≤ z) (hu : z ≤ x + 1) (hp : 0 < f z) : 0 < f x := by
    obtain ⟨hw, ha, hb⟩ := valid hd hx
    have hz' : z ∈ Icc (lo x) (hi d x) := ⟨max_le hz.1 hl, le_min hz.2 hu⟩
    have hi' := intervalIntegral.integral_pos hw hf.continuousOn
      (fun t ht ↦ hn t ⟨ha.trans ht.1.le, ht.2.trans hb⟩) ⟨z, hz', hp⟩
    refine lt_of_le_of_ne (hn x hx) ?_
    intro hzero
    rw [he x hx, ← hzero, mul_zero] at hi'
    exact lt_irrefl _ hi'
  obtain ⟨y, hy, hp⟩ := hex
  have reach (m : ℕ) : ∀ x ∈ Icc 0 d, y - m ≤ x → x ≤ y + m → 0 < f x := by
    induction m with
    | zero =>
      intro x _ hl hu
      simp only [Nat.cast_zero, sub_zero, add_zero] at hl hu
      rwa [le_antisymm hu hl]
    | succ m ih =>
      intro x hx hl hu
      rw [Nat.cast_succ] at hl hu
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      rcases lt_or_ge (x + 1) y with h | h
      · have hz : x + 1 ∈ Icc 0 d := ⟨by linarith [hx.1], h.le.trans hy.2⟩
        exact step x (x + 1) hx hz (by linarith) le_rfl
          (ih _ hz (by linarith) (by linarith))
      rcases lt_or_ge y (x - 1) with h' | h'
      · have hz : x - 1 ∈ Icc 0 d := ⟨hy.1.trans h'.le, by linarith [hx.2]⟩
        exact step x (x - 1) hx hz le_rfl (by linarith)
          (ih _ hz (by linarith) (by linarith))
      exact step x y hx hy h' h hp
  obtain ⟨n, hnd⟩ := exists_nat_gt d
  intro x hx
  exact reach n x hx (by linarith [hy.2, hx.1]) (by linarith [hy.1, hx.2])

#print axioms positive_eigen
end
end Slit
