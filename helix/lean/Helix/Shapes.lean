import Mathlib.Data.Set.Card
import Helix.PaleyCost
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]

/-- Multiplication by a nonzero square permutes the nonzero squares. -/
private theorem scale_Q {r : ZMod p} (hr : r ∈ Q p) :
    (Q p).image (fun j ↦ r * j) = Q p := by
  obtain ⟨hr0, hs⟩ := (mem_Q r).mp hr
  apply eq_of_subset_of_card_le
  · apply image_subset_iff.mpr
    intro j hj
    obtain ⟨hj0, hj'⟩ := (mem_Q j).mp hj
    exact (mem_Q _).mpr ⟨mul_ne_zero hr0 hj0, hs.mul hj'⟩
  · rw [card_image_of_injective _ (mul_right_injective₀ hr0)]

/-- The two signed translation families constitute the full affine orbit. -/
theorem shape_affine (hp7 : 7 ≤ p) (hp4 : p % 4 = 3) (S : Finset (ZMod p)) :
    OptimalShape S ↔ ∃ d a : ZMod p, a ≠ 0 ∧ S = (Q p).image (fun j ↦ d + a*j) := by
  constructor
  · rintro ⟨d, h | h⟩
    · exact ⟨d, 1, one_ne_zero, by simpa using h⟩
    · exact ⟨d, -1, neg_ne_zero.mpr one_ne_zero, by simpa [sub_eq_add_neg] using h⟩
  rintro ⟨d, a, ha, rfl⟩
  refine ⟨d, ?_⟩
  by_cases hs : IsSquare a
  · left
    have he := scale_Q ((mem_Q a).mpr ⟨ha, hs⟩)
    conv_rhs => rw [← he, image_image]
    rfl
  right
  have hodd : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact ne_of_gt (lt_of_lt_of_le (by decide : 2 < 7) hp7)
  have hn : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hodd, ZMod.card, ZMod.χ₄_nat_eq_if_mod_four]
    simp [Nat.odd_of_mod_four_eq_three hp4, hp4]
  have hna : IsSquare (-a) := by
    apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr ha)).mp
    rw [← neg_one_mul a, map_mul, hn, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
    norm_num
  have he := scale_Q ((mem_Q (-a)).mpr ⟨neg_ne_zero.mpr ha, hna⟩)
  conv_rhs => rw [← he, image_image]
  simp [Function.comp_def]

/-- With the site labels fixed, the sign and center are both uniquely recoverable. -/
theorem shape_count (hp7 : 7 ≤ p) (hp4 : p % 4 = 3) :
    Set.ncard {S : Finset (ZMod p) | OptimalShape S} = 2*p := by
  obtain ⟨hc, _, _, r, hr, hr'⟩ := paley hp7 hp4
  have hsum : ∑ j ∈ Q p, j = (0 : ZMod p) := by
    have he : r * ∑ j ∈ Q p, j = ∑ j ∈ Q p, j := by
      conv_rhs =>
        rw [← scale_Q hr, sum_image (mul_right_injective₀ ((mem_Q _).mp hr).1).injOn]
      rw [mul_sum]
    apply (mul_eq_zero.mp (show (r - 1) * ∑ j ∈ Q p, j = 0 by
      rw [sub_mul, one_mul, he, sub_self])).resolve_left
    exact ((mem_Q _).mp hr').1
  have hm : ((Q p).card : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hc]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  let f : ZMod p × Bool → Finset (ZMod p) := fun x ↦
    if x.2 then (Q p).image (fun j ↦ x.1 - j) else (Q p).image (fun j ↦ x.1 + j)
  have center (d : ZMod p) (b : Bool) : ∑ j ∈ f (d, b), j = (Q p).card * d := by
    cases b
    · change ∑ j ∈ (Q p).image (fun j ↦ d + j), j = (Q p).card * d
      rw [sum_image (add_right_injective d).injOn, sum_add_distrib, hsum]
      simp
    · change ∑ j ∈ (Q p).image (fun j ↦ d - j), j = (Q p).card * d
      have hi : Function.Injective (fun j ↦ d - j) := sub_right_injective
      rw [sum_image hi.injOn, sum_sub_distrib, hsum]
      simp
  have signs (d : ZMod p) : f (d, false) ≠ f (d, true) := by
    intro he
    have hmem : d + 1 ∈ f (d, false) :=
      mem_image.mpr ⟨1, (mem_Q _).mpr ⟨one_ne_zero, IsSquare.one⟩, rfl⟩
    rw [he] at hmem
    change d + 1 ∈ (Q p).image (fun j ↦ d - j) at hmem
    obtain ⟨j, hj, heq⟩ := mem_image.mp hmem
    have hj' : j = -1 := by linear_combination -heq
    subst j
    have hn := ((mem_Q _).mp hj).2
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card] at hn
    exact hn hp4
  have hi : Function.Injective f := by
    rintro ⟨d, b⟩ ⟨e, c⟩ he
    have hd : d = e := by
      apply mul_left_cancel₀ hm
      rw [← center d b, ← center e c, he]
    subst e
    cases b <;> cases c
    · rfl
    · exact (signs d he).elim
    · exact (signs d he.symm).elim
    · rfl
  have hrange : {S : Finset (ZMod p) | OptimalShape S} = Set.range f := by
    ext S
    constructor
    · rintro ⟨d, h | h⟩
      · exact ⟨(d, false), h.symm⟩
      · exact ⟨(d, true), h.symm⟩
    · rintro ⟨⟨d, b⟩, rfl⟩
      cases b
      · exact ⟨d, Or.inl rfl⟩
      · exact ⟨d, Or.inr rfl⟩
  rw [hrange, Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card,
    Fintype.card_prod, ZMod.card, Fintype.card_bool, Nat.mul_comm]

end Helix
