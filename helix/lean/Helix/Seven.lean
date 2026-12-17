import Helix.Fourier
import Helix.Paley
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix

/-- The prime modulus in the exceptional case. -/
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Translation contributes a unit phase, and dilation rescales the frequency. -/
private theorem seven_affine (B : Finset (ZMod 7)) (a d k : ZMod 7) (hd : d ≠ 0) :
    ‖W (B.image fun j ↦ a + d * j) k‖ = ‖W B (k * d)‖ := by
  have hi : Set.InjOn (fun j : ZMod 7 ↦ a + d * j) ↑B := by
    intro i _ j _ hij
    exact mul_left_cancel₀ hd (add_left_cancel hij)
  unfold W
  rw [sum_image hi]
  simp only [mul_add, AddChar.map_add_eq_mul, ← mul_assoc, ← mul_sum]
  rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]

/-- Two differences from one point give five possible ratios.
Three yield progressions and the other two give affine copies of the squares. -/
private theorem seven_shape (S : Finset (ZMod 7)) (hc : S.card = 3) :
    ∃ a d : ZMod 7, d ≠ 0 ∧
      (S = ({-1, 0, 1} : Finset (ZMod 7)).image (fun j ↦ a + d * j) ∨
       S = (Q 7).image (fun j ↦ a + d * j)) := by
  have hQ : Q 7 = {1, 2, 4} := by
    ext j
    simp only [Q, mem_filter, mem_univ, true_and, IsSquare, mem_insert, mem_singleton]
    revert j
    decide
  have ratios : ∀ u v : ZMod 7, u ≠ 0 → v ≠ 0 → u ≠ v →
      v = 2 * u ∨ u = 2 * v ∨ v = -u ∨ v = 3 * u ∨ u = 3 * v := by
    decide
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hc
  have hu := sub_ne_zero.mpr hxy.symm
  have hv := sub_ne_zero.mpr hxz.symm
  rcases ratios (y - x) (z - x) hu hv (fun he ↦ hyz (sub_left_inj.mp he)) with
    he | he | he | he | he
  · refine ⟨y, y - x, hu, Or.inl ?_⟩
    simp only [image_insert, image_singleton, mul_neg, mul_one, mul_zero, add_zero]
    rw [show y + -(y - x) = x by ring, show y + (y - x) = z by linear_combination -he]
  · refine ⟨z, z - x, hv, Or.inl ?_⟩
    simp only [image_insert, image_singleton, mul_neg, mul_one, mul_zero, add_zero]
    rw [show z + -(z - x) = x by ring, show z + (z - x) = y by linear_combination -he,
      pair_comm y z]
  · refine ⟨x, y - x, hu, Or.inl ?_⟩
    simp only [image_insert, image_singleton, mul_neg, mul_one, mul_zero, add_zero]
    rw [show x + -(y - x) = z by linear_combination -he, show x + (y - x) = y by ring,
      pair_comm y z, insert_comm x z]
  · refine ⟨x - (y - x), y - x, hu, Or.inr ?_⟩
    simp only [hQ, image_insert, image_singleton, mul_one, sub_add_cancel]
    rw [show x - (y - x) + (y - x) * 2 = y by ring,
      show x - (y - x) + (y - x) * 4 = z by linear_combination -he]
  · refine ⟨x - (z - x), z - x, hv, Or.inr ?_⟩
    simp only [hQ, image_insert, image_singleton, mul_one, sub_add_cancel]
    rw [show x - (z - x) + (z - x) * 2 = z by ring,
      show x - (z - x) + (z - x) * 4 = y by linear_combination -he, pair_comm y z]

/-- A nonflat triple has a large coefficient at the inverse of its common step. -/
theorem seven_gap (S : Finset (ZMod 7)) (hc : S.card = 3) (hn : ¬ Flat S) :
    ∃ t : ZMod 7, t ≠ 0 ∧ 15 / 7 ≤ ‖W S t‖ := by
  obtain ⟨a, d, hd, hS | hS⟩ := seven_shape S hc
  · refine ⟨d⁻¹, inv_ne_zero hd, ?_⟩
    rw [hS, seven_affine _ _ _ _ hd, inv_mul_cancel₀ hd]
    apply le_trans _ (Complex.re_le_norm _)
    rw [W, sum_insert (by decide), sum_insert (by decide), sum_singleton]
    have hr : (ZMod.stdAddChar (1 : ZMod 7)).re = Real.cos (2 * Real.pi / 7) := by
      have he := ZMod.stdAddChar_coe (N := 7) 1
      norm_num at he
      rw [he, Complex.exp_re]
      norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
    simp only [one_mul, AddChar.map_neg_eq_conj, AddChar.map_zero_eq_one,
      Complex.add_re, Complex.conj_re, Complex.one_re, hr]
    have hπ : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / 7)]
  · exfalso
    apply hn
    intro k hk
    rw [hS, seven_affine _ _ _ _ hd]
    exact (paley (p := 7) le_rfl (by decide)).2.1 _ (mul_ne_zero hk hd)

end Helix
