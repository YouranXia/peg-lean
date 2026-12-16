import BudgetBound
import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false
namespace Slit
noncomputable section
open Finset

/-- The reciprocal squares are dominated by a telescoping difference. -/
private lemma budget_tail_sum (n : ℕ) :
    (∑ j ∈ range n, (1 / ((j : ℝ) + 1)) ^ 2) ≤ 2 := by
  let f : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  calc
    _ ≤ ∑ j ∈ range n, 2 * (f j - f (j + 1)) := by
      apply sum_le_sum
      intro j _
      dsimp only [f]
      push_cast
      field_simp
      linarith only [Nat.cast_nonneg (α := ℝ) j]
    _ ≤ 2 := by
      rw [← mul_sum, sum_range_sub']
      have hz : 0 ≤ f n := by unfold f; positivity
      have h0 : f 0 = 1 := by simp [f]
      linarith only [hz, h0]

/-- Summing the squared escape budgets from the two ends of the interval. -/
theorem Principal.budget_sum {d r : ℝ} {φ : ℝ → ℝ} (h : Principal d r φ) (n : ℕ) :
    (∑ j ∈ range n, 129 * (budget d r j ^ 2 + budget d r (n - 1 - j) ^ 2)) ≤
      50000000000000 * ((n : ℝ) / d ^ 2 + d ^ 2) := by
  have hterm (j : ℕ) : budget d r j ^ 2 ≤
      80000000000 * ((1 / d) ^ 2 + d ^ 2 * (1 / ((j : ℝ) + 1)) ^ 2) := by
    calc
      _ ≤ (200000 * (1 / d + d / ((j : ℝ) + 1))) ^ 2 :=
        pow_le_pow_left₀ (h.budget_nn j) (h.budget_le j) 2
      _ ≤ 80000000000 * ((1 / d) ^ 2 + (d / ((j : ℝ) + 1)) ^ 2) := by
        linarith only [sq_nonneg (1 / d - d / ((j : ℝ) + 1))]
      _ = _ := by ring
  have hb := sum_le_sum (s := range n) (fun j _ ↦ hterm j)
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
    div_pow, one_pow, ← mul_div_assoc, mul_one] at hb
  have ht := mul_le_mul_of_nonneg_left (budget_tail_sum n) (sq_nonneg d)
  have hn : 0 ≤ (n : ℝ) / d ^ 2 := by positivity
  rw [← mul_sum, sum_add_distrib, sum_range_reflect (fun i ↦ budget d r i ^ 2)]
  linarith only [hb, ht, hn, sq_nonneg d]

#print axioms Principal.budget_sum

end
end Slit
