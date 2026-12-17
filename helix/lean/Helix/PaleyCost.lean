import Helix.Paley
import Helix.Fourier
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]

theorem mem_Q (r : ZMod p) : r ∈ Q p ↔ r ≠ 0 ∧ IsSquare r := by
  classical
  simp [Q]

theorem W_scale {r : ZMod p} (hr : r ∈ Q p) (t : ZMod p) :
    W (Q p) (r*t) = W (Q p) t := by
  obtain ⟨hr0,hs⟩ := (mem_Q r).mp hr
  have hi : Function.Injective (fun j ↦ r * j) := mul_right_injective₀ hr0
  have he : (Q p).image (fun j ↦ r*j) = Q p := by
    apply eq_of_subset_of_card_le
    · apply image_subset_iff.mpr
      intro j hj
      obtain ⟨hj0,hj'⟩ := (mem_Q j).mp hj
      exact (mem_Q _).mpr ⟨mul_ne_zero hr0 hj0, hs.mul hj'⟩
    · rw [card_image_of_injective _ hi]
  unfold W
  conv_rhs => rw [← he, sum_image hi.injOn]
  apply sum_congr rfl
  intro j _
  rw [mul_comm r t, mul_assoc]

private theorem diffs (x y z : ℝ) (hx : x^2 = z^2) (hy : y^2 = z^2) :
    0 ≤ (x-z)*(y-z) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with rfl | h1
  · simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with rfl | h2
  · simp
  rw [h1,h2]
  exact mul_self_nonneg _

theorem paley_triples (hp7 : 7 ≤ p) (hp4 : p % 4 = 3) :
    (∀ k l : ZMod p, k ≠ 0 → l ≠ 0 → k ≠ l → -(h p / 2) ≤ T (Q p) k l) ∧
    (∃ k l : ZMod p, k ≠ 0 ∧ l ≠ 0 ∧ k ≠ l ∧ T (Q p) k l = -(h p / 2)) := by
  obtain ⟨_,hf,hr,r,hr1,hr2⟩ := paley hp7 hp4
  have him (k : ZMod p) (hk : k ≠ 0) : (W (Q p) k).im ^ 2 = h p - 1/4 := by
    have e := hf k hk
    rw [Complex.sq_norm, Complex.normSq_apply, hr k hk] at e
    linarith
  have eqn (k l : ZMod p) (hk : k ≠ 0) (hl : l ≠ 0) (hne : k ≠ l) :
      T (Q p) k l + h p / 2 = ((W (Q p) k).im - (W (Q p) l).im) *
        ((W (Q p) (l-k)).im - (W (Q p) l).im) / 2 := by
    simp only [T, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      hr k hk, hr l hl, hr (l-k) (sub_ne_zero.mpr hne.symm)]
    linarith [him l hl]
  constructor
  · intro k l hk hl hne
    have hn := sub_ne_zero.mpr hne.symm
    have e := diffs _ _ _ ((him k hk).trans (him l hl).symm)
      ((him (l-k) hn).trans (him l hl).symm)
    linarith [eqn k l hk hl hne]
  · have hn := ((mem_Q r).mp hr1).1
    have hd : (1:ZMod p) ≠ r := (sub_ne_zero.mp ((mem_Q _).mp hr2).1).symm
    refine ⟨1,r,one_ne_zero,hn,hd,?_⟩
    have e := eqn 1 r one_ne_zero hn hd
    have he := W_scale hr1 1
    rw [mul_one] at he
    rw [he, sub_self, zero_mul, zero_div] at e
    linarith

end Helix
