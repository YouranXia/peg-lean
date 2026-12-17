import Helix.Model
import Mathlib.Analysis.RCLike.Basic
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]

theorem W_zero (S : Finset (ZMod p)) : W S 0 = (S.card : ℂ) := by
  simp [W, AddChar.map_zero_eq_one]

theorem W_neg (S : Finset (ZMod p)) (k : ZMod p) :
    W S (-k) = conj (W S k) := by
  simp [W, neg_mul, AddChar.map_neg_eq_conj]

theorem ortho (a : ZMod p) :
    (∑ k : ZMod p, ZMod.stdAddChar (k*a)) = if a=0 then (p:ℂ) else 0 := by
  split_ifs with ha
  · simp [ha, AddChar.map_zero_eq_one, ZMod.card]
  · simpa only [AddChar.mulShift_apply, mul_comm] using
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p ha)

theorem inversion (S : Finset (ZMod p)) (j : ZMod p) :
    (∑ k : ZMod p, conj (W S k) * ZMod.stdAddChar (k*j)) =
      if j ∈ S then (p : ℂ) else 0 := by
  have e (k i : ZMod p) : conj (ZMod.stdAddChar (k*i)) * ZMod.stdAddChar (k*j) =
      ZMod.stdAddChar (k*(j-i)) := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [W, map_sum, sum_mul, e]
  rw [sum_comm]
  simp only [ortho, sub_eq_zero]
  simp

theorem corr (S : Finset (ZMod p)) (t : ZMod p) :
    (∑ k : ZMod p, conj (W S k)*W S (k+t)) = (p:ℂ)*W S t := by
  have e (k : ZMod p) : conj (W S k) * W S (k+t) =
      ∑ j ∈ S, conj (W S k) * ZMod.stdAddChar (k*j) * ZMod.stdAddChar (t*j) := by
    simp only [W, add_mul, AddChar.map_add_eq_mul, mul_sum, mul_assoc]
  simp_rw [e]
  rw [sum_comm, W, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← sum_mul, inversion, if_pos hj]

theorem parseval (S : Finset (ZMod p)) :
    ∑ k : ZMod p, ‖W S k‖ ^ 2 = (p : ℝ) * S.card := by
  have E := corr S 0
  simp only [add_zero, W_zero, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at E
  exact_mod_cast E

theorem size (hp7 : 7 ≤ p) {S : Finset (ZMod p)} (hc : S.card = (p - 1) / 2) :
    (S.card : ℝ) = m p := by
  have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have he : 2 * S.card + 1 = p := by obtain ⟨n, hn⟩ := ho; omega
  have hr : 2 * (S.card : ℝ) + 1 = p := by exact_mod_cast he
  unfold m
  linarith

end Helix
