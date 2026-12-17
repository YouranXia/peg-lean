import CubicTest
import TailRatios

set_option autoImplicit false
namespace Slit
noncomputable section

/-- The cubic test has a positive contraction factor for wide slits. -/
lemma oddRate_pos {d : ℝ} (hd : 16 ≤ d) : 0 < oddRate d := by
  have hp : 0 < d / 2 + 1 := by linarith
  rw [oddRate, sub_pos, div_lt_iff₀ (pow_pos hp 2)]
  nlinarith [sq_nonneg d]

/-- Relative to the principal mode, the odd cubic decays on the scale of the width squared. -/
theorem Principal.odd_power {d r : ℝ} {φ : ℝ → ℝ} (h : Principal d r φ)
    (hd : 16 ≤ d) (n : ℕ) : (oddRate d / r) ^ n ≤ 4 * d ^ 2 / ((n : ℝ) + 1) := by
  have hp := h.dp
  have hr := h.rp
  have he := h.toEigen.energy_upper h.pos h.wide
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)] at he
  have hπ : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hc : 3 ≤ (1 - oddRate d) * d ^ 2 := by
    rw [oddRate, sub_sub_cancel, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (d - 16)]
  let q := oddRate d / r
  have hq : 0 < q := div_pos (oddRate_pos hd) hr
  have hgap : q * (4 * d ^ 2) ≤ 4 * d ^ 2 - 1 := by
    unfold q
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    linarith only [he, hc, hπ, h.lt]
  have hle : q ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < 4 * d ^ 2 by positivity)
    linarith only [hgap]
  have hb : q ^ n * ((n : ℝ) + 4 * d ^ 2) ≤ 4 * d ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ, mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq.le n)) ih
      linarith only [hgap, hle, mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) n)]
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (d - 16)])
    (pow_nonneg hq.le n)).trans hb

#print axioms oddRate_pos
#print axioms Principal.odd_power

end
end Slit
