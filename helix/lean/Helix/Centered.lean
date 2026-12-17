import Helix.Cost
import Helix.PaleyCost
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]
def col (S : Finset (ZMod p)) (k j : ZMod p) : ℂ :=
  ZMod.stdAddChar (k*j) - (∑ i ∈ S, ZMod.stdAddChar (k*i)) / S.card

def innerC (S : Finset (ZMod p)) (k l : ZMod p) : ℂ :=
  ∑ j ∈ S, conj (col S k j) * col S l j

def lengthSq (S : Finset (ZMod p)) (k : ZMod p) : ℝ :=
  ∑ j ∈ S, ‖col S k j‖ ^ 2

def columnCost (S : Finset (ZMod p)) (k l : ZMod p) : ℝ :=
  lengthSq S k / (2 * (S.card:ℝ)) *
    (1 - ‖innerC S k l‖ / Real.sqrt (lengthSq S k * lengthSq S l))

/-- Expanding the two means gives the Fourier formula for the centered Gram entry. -/
private theorem gram_inner (S : Finset (ZMod p)) (hc : 0 < S.card) (k l : ZMod p) :
    gram S k l = (S.card : ℂ) * innerC S k l := by
  have hz : (S.card : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have he : (∑ j ∈ S, conj (ZMod.stdAddChar (k*j)) * ZMod.stdAddChar (l*j)) =
      W S (l-k) := by
    apply sum_congr rfl
    intro j _
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  change gram S k l = (S.card : ℂ) * ∑ j ∈ S,
    conj (ZMod.stdAddChar (k*j) - W S k / S.card) * (ZMod.stdAddChar (l*j) - W S l / S.card)
  simp only [map_sub, map_div₀, map_natCast, sub_mul, mul_sub, sum_sub_distrib]
  rw [he, ← sum_mul, ← map_sum, ← mul_sum, sum_const, nsmul_eq_mul]
  unfold gram W
  field_simp
  ring

/-- Combining the two possible orders of a frequency pair gives the symmetric cost. -/
private theorem cost_ordered (S : Finset (ZMod p)) (hc : 0 < S.card) (k l : ZMod p)
    (hk : 0 < lengthSq S k) (hl : 0 < lengthSq S l) :
    cost S k l = min (columnCost S k l) (columnCost S l k) * (2 * (S.card : ℝ) ^ 2) := by
  have hm : 0 < (S.card : ℝ) := by positivity
  have diag (i : ZMod p) : energy S i = (S.card : ℝ) * lengthSq S i := by
    have e := gram_inner S hc i i
    rw [gram, sub_self, W_zero, innerC] at e
    simp only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at e
    unfold energy lengthSq
    rw [sq (S.card : ℝ)]
    exact_mod_cast e
  have flip : innerC S l k = conj (innerC S k l) := by
    simp only [innerC, map_sum, map_mul, starRingEnd_self_apply, mul_comm]
  have hfac : 0 ≤ 1 - ‖innerC S k l‖ / Real.sqrt (lengthSq S k * lengthSq S l) := by
    apply sub_nonneg.mpr
    apply (div_le_one (by positivity)).mpr
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_conj]
    exact Real.le_sqrt_of_sq_le
      (sum_mul_sq_le_sq_mul_sq S (fun j ↦ ‖col S k j‖) (fun j ↦ ‖col S l j‖))
  unfold cost columnCost
  rw [gram_inner S hc, diag k, diag l, norm_mul, Complex.norm_natCast,
    show (S.card : ℝ) * lengthSq S k * (S.card * lengthSq S l) =
      (S.card : ℝ) ^ 2 * (lengthSq S k * lengthSq S l) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le, mul_div_mul_left _ _ hm.ne',
    flip, Complex.norm_conj, mul_comm (lengthSq S l) (lengthSq S k),
    min_mul_of_nonneg _ _ hfac, min_mul_of_nonneg _ _ (by positivity)]
  congr 1 <;> field_simp

/-- The radius is attained by an ordered pair of nonzero centered columns. -/
theorem centered_formula (S : Finset (ZMod p)) (hc : 3 ≤ S.card) :
    IsLeast {v : ℝ | ∃ k l : ZMod p, k ≠ 0 ∧ l ≠ 0 ∧ k ≠ l ∧ columnCost S k l = v}
      (radiusSq S) ∧ (∀ k : ZMod p, k ≠ 0 → 0 < lengthSq S k) := by
  have hs : 0 < S.card := by omega
  have hp (k : ZMod p) (hk : k ≠ 0) : 0 < lengthSq S k := by
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < S.card by omega)
    have hne : col S k a ≠ col S k b := by
      unfold col
      intro h
      exact hab (mul_left_cancel₀ hk (ZMod.injective_stdAddChar (sub_left_inj.mp h)))
    apply sum_pos' (fun _ _ ↦ sq_nonneg _)
    by_cases he : col S k a = 0
    · rw [he] at hne
      exact ⟨b, hb, pow_pos (norm_pos_iff.mpr hne.symm) _⟩
    · exact ⟨a, ha, pow_pos (norm_pos_iff.mpr he) _⟩
  have hpair : (pairs p).Nonempty := by
    have hu : 1 < (univ.erase (0 : ZMod p)).card := by
      rw [card_erase_of_mem (mem_univ _)]
      have ht := card_le_card (subset_univ S)
      omega
    obtain ⟨k,hk,l,hl,hne⟩ := one_lt_card.mp hu
    exact ⟨(k,l), mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hk).1, (mem_erase.mp hl).1, hne⟩⟩
  have hd : 0 < 2 * (S.card : ℝ) ^ 2 := by positivity
  refine ⟨⟨?_, ?_⟩, hp⟩
  · obtain ⟨⟨k,l⟩, he, hmin⟩ := (pairs p).exists_min_image (fun u ↦ cost S u.1 u.2) hpair
    obtain ⟨hk,hl,hne⟩ := (mem_filter.mp he).2
    have heq : cost S k l = radiusSq S * (2 * (S.card : ℝ) ^ 2) := by
      refine le_antisymm (sample_bound S hs k l hk hl hne _ ?_) (sample_min S hs k l hk hl hne)
      intro i j hi hj hij
      exact hmin (i,j) (mem_filter.mpr ⟨mem_univ _, hi, hj, hij⟩)
    rw [cost_ordered S hs k l (hp k hk) (hp l hl)] at heq
    have e := mul_right_cancel₀ hd.ne' heq
    rcases min_choice (columnCost S k l) (columnCost S l k) with h | h
    · exact ⟨k,l,hk,hl,hne,h.symm.trans e⟩
    · exact ⟨l,k,hl,hk,hne.symm,h.symm.trans e⟩
  · rintro v ⟨k,l,hk,hl,hne,rfl⟩
    have hb := sample_min S hs k l hk hl hne
    rw [cost_ordered S hs k l (hp k hk) (hp l hl)] at hb
    exact (le_of_mul_le_mul_right hb hd).trans (min_le_left _ _)

end Helix
