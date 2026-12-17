import Helix.Cost
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]

/-- Comparison value for the scaled pair cost. -/
def bound (p : ℕ) : ℝ := m p ^ 2 - h p - h p * Real.sqrt p

omit [Fact p.Prime] in
theorem bound_pos (hp7 : 7 ≤ p) : 0 < bound p := by
  have hp : (7:ℝ) ≤ p := by exact_mod_cast hp7
  have hq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  have hs : Real.sqrt p ≤ ((p:ℝ)-1)/2 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  unfold bound m h
  nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ (p:ℝ)+1 by positivity),
    mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ (p:ℝ) + 1 by positivity)]

theorem shift_sum {S : Finset (ZMod p)} (t : ZMod p) (ht : t ≠ 0) :
    ∑ k ∈ (univ.erase (0 : ZMod p)).erase (-t), gram S k (k + t) =
      (((p : ℂ) - 2) * S.card - ((p:ℂ) - 2 * S.card)) * W S t := by
  have hm : -t ∈ univ.erase (0 : ZMod p) := by simp [ht]
  have term (k : ZMod p) : gram S k (k+t) =
      (S.card:ℂ)*W S t - conj (W S k)*W S (k+t) := by
    rw [gram, add_sub_cancel_left]
  simp only [term]
  rw [sum_erase_eq_sub hm, sum_erase_eq_sub (mem_univ _)]
  simp only [sum_sub_distrib, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, corr, W_zero, zero_add, W_neg, neg_add_cancel,
    starRingEnd_self_apply, map_natCast]
  ring_nf

theorem energy_sum (hp7 : 7 ≤ p) {S : Finset (ZMod p)} (hc : S.card = (p-1)/2)
    (t : ZMod p) (ht : t ≠ 0) :
    ∑ k ∈ (univ.erase (0 : ZMod p)).erase (-t),
      (‖W S k‖ ^ 2 + ‖W S (k+t)‖ ^ 2) / 2 =
      ((p:ℝ) - 1) * h p - ‖W S t‖ ^ 2 := by
  have hm : -t ∈ univ.erase (0 : ZMod p) := by simp [ht]
  have sh : ∑ k : ZMod p, ‖W S (k+t)‖ ^ 2 = (p:ℝ)*S.card := by
    rw [← parseval S]
    exact Equiv.sum_comp (Equiv.addRight t) (fun k ↦ ‖W S k‖ ^ 2)
  rw [sum_erase_eq_sub hm, sum_erase_eq_sub (mem_univ _), ← sum_div,
    sum_add_distrib, sh, parseval, zero_add, neg_add_cancel, W_zero, W_neg,
    Complex.norm_conj, Complex.norm_natCast, size hp7 hc, m, h]
  ring

theorem necessary (hp7 : 7 ≤ p) {S : Finset (ZMod p)} (hc : S.card = (p-1)/2)
    (hb : ∀ k l : ZMod p, k ≠ 0 → l ≠ 0 → k ≠ l → bound p ≤ cost S k l)
    (t : ZMod p) (ht : t ≠ 0) :
    h p - ‖W S t‖ ^ 2 + (((p:ℝ) - 2) * m p - 1) * ‖W S t‖ ≤
      ((p:ℝ) - 2) * h p * Real.sqrt p := by
  let A := (univ.erase (0 : ZMod p)).erase (-t)
  have ca : (A.card : ℝ) = p - 2 := by
    unfold A
    rw [card_erase_of_mem (by simp [ht]), card_erase_of_mem (mem_univ _), card_univ,
      ZMod.card, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
    ring
  have sumle : ∑ k ∈ A, (bound p + (‖W S k‖ ^ 2 + ‖W S (k+t)‖ ^ 2) / 2 +
      ‖gram S k (k+t)‖) ≤ ∑ _k ∈ A, (S.card : ℝ)^2 := by
    refine sum_le_sum fun k hk ↦ ?_
    simp only [A, mem_erase, mem_univ, and_true] at hk
    have hkt : k + t ≠ 0 := by exact fun e ↦ hk.1 (eq_neg_of_add_eq_zero_left e)
    have hd : k ≠ k + t := by simpa using ht
    have hb' := hb k (k+t) hk.2 hkt hd
    exact le_trans (add_le_add_left (add_le_add_left hb' _) _)
      (cost_upper S k (k+t) ((bound_pos hp7).trans_le hb'))
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    ca, energy_sum hp7 hc t ht, size hp7 hc] at sumle
  have n := norm_sum_le A (fun k ↦ gram S k (k+t))
  have sh : ∑ k ∈ A, gram S k (k+t) =
      ((((p:ℝ) - 2)*m p - 1 : ℝ) : ℂ) * W S t := by
    rw [shift_sum t ht]
    have ec : (S.card : ℂ) = (m p : ℂ) := by exact_mod_cast size hp7 hc
    rw [ec, m]
    push_cast
    ring
  have hp : (7:ℝ) ≤ p := by exact_mod_cast hp7
  have pos : 0 ≤ ((p:ℝ)-2)*m p-1 := by unfold m; nlinarith
  rw [sh, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg pos] at n
  unfold bound at sumle
  linarith

end Helix
