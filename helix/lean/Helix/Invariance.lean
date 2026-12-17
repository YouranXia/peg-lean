import Helix.Rigidity
import Helix.Cost
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]

theorem same_radius {A B : Finset (ZMod p)} (hc : A.card = B.card)
    (hn : ∀ k, ‖W A k‖ = ‖W B k‖) (ht : ∀ k l, T A k l = T B k l) :
    radiusSq A = radiusSq B := by
  have hg (k l : ZMod p) : ‖gram A k l‖ = ‖gram B k l‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [gram_norm, gram_norm, hc, hn, hn, hn, ht]
  have e (k l : ZMod p) : cost A k l = cost B k l := by
    simp only [cost, energy, hn, hg, hc]
  simp only [radiusSq, e, hc]

theorem translated (S : Finset (ZMod p)) (d : ZMod p) :
    radiusSq (S.image (fun j ↦ d+j)) = radiusSq S := by
  have hχ (t : ZMod p) : ‖ZMod.stdAddChar t‖ = 1 := by
    simp [ZMod.stdAddChar_apply]
  have hw (t : ZMod p) : W (S.image (fun j ↦ d+j)) t =
      ZMod.stdAddChar (t*d) * W S t := by
    rw [W, sum_image (add_right_injective d).injOn, W, mul_sum]
    simp only [mul_add, AddChar.map_add_eq_mul]
  refine same_radius (card_image_of_injective _ (add_right_injective d)) ?_ ?_
  · intro t
    rw [hw, norm_mul, hχ, one_mul]
  · intro k l
    have he : ZMod.stdAddChar (k*d) * ZMod.stdAddChar ((l-k)*d) *
        conj (ZMod.stdAddChar (l*d)) = 1 := by
      rw [← AddChar.map_add_eq_mul, show k*d+(l-k)*d=l*d by ring,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ, one_pow, Complex.ofReal_one]
    simp only [T, hw, map_mul]
    apply congrArg Complex.re
    linear_combination (W S k * W S (l-k) * conj (W S l)) * he

theorem reflected (S : Finset (ZMod p)) : radiusSq (mirror S) = radiusSq S := by
  refine same_radius (card_image_of_injective _ neg_injective) ?_ ?_
  · intro t
    rw [mirror_W, W_neg, Complex.norm_conj]
  · intro k l
    simp only [T, mirror_W, W_neg]
    rw [← Complex.conj_re (W S k * _ * _)]
    simp only [map_mul]

theorem shape_suffices {S : Finset (ZMod p)} (hs : OptimalShape S) :
    radiusSq S = radiusSq (Q p) := by
  obtain ⟨d,hd|hd⟩ := hs
  · rw [hd, translated]
  · have he := (translated (mirror (Q p)) d).trans (reflected (Q p))
    rw [hd]
    simpa only [mirror,image_image,Function.comp_def,sub_eq_add_neg] using he

end Helix
