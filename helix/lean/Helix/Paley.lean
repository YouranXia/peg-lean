import Helix.Model
import Mathlib.NumberTheory.GaussSum

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]

/-- The character of the nonzero squares, with the zero term separated out. -/
private theorem square_sum (ψ : AddChar (ZMod p) ℂ) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ψ +
      (∑ x, ψ x) = 2 * (∑ x ∈ Q p, ψ x) + 1 := by
  classical
  have hz : (∑ x : ZMod p, if x = 0 then (1 : ℂ) else 0) = 1 := by simp
  rw [gaussSum, Q, sum_filter, mul_sum, ← hz, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : x = 0
  · simp [hx]
  by_cases hs : IsSquare x
  · simp [MulChar.ringHomComp_apply, (quadraticChar_one_iff_isSquare hx).mpr hs,
      hs, hx, two_mul]
  · simp [MulChar.ringHomComp_apply, quadraticChar_neg_one_iff_not_isSquare.mpr hs, hs, hx]

/-- A pair of consecutive squares from the identity 5² − 3² = 4². -/
private theorem consecutive_squares (hp7 : 7 ≤ p) :
    ∃ r : ZMod p, r ∈ Q p ∧ r - 1 ∈ Q p := by
  have hsmall (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff n p).mp (Nat.not_dvd_of_pos_of_lt hn hlt)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using hsmall 3 (by decide) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := by simpa using hsmall 4 (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by simpa using hsmall 5 (by decide) (by omega)
  have he : (5 / 4 : ZMod p) ^ 2 - 1 = (3 / 4) ^ 2 := by
    field_simp
    ring
  refine ⟨(5 / 4) ^ 2, ?_, ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _, pow_ne_zero _ (div_ne_zero h5 h4), IsSquare.sq _⟩
  · rw [he]
    exact mem_filter.mpr ⟨mem_univ _, pow_ne_zero _ (div_ne_zero h3 h4), IsSquare.sq _⟩

/-- The Paley set has constant Fourier modulus and an explicit consecutive pair. -/
theorem paley (hp7 : 7 ≤ p) (hp4 : p % 4 = 3) :
    (Q p).card = (p - 1) / 2 ∧ Flat (Q p) ∧
    (∀ k : ZMod p, k ≠ 0 → (W (Q p) k).re = -(1 / 2)) ∧
    (∃ r : ZMod p, r ∈ Q p ∧ r - 1 ∈ Q p) := by
  classical
  let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hodd : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hχ : χ ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ)
      (Int.cast_injective (α := ℂ))).mpr
    exact quadraticChar_ne_one hodd
  have hneg : χ (-1) = -1 := by
    have hn : ¬IsSquare (-1 : ZMod p) := by
      rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
      exact not_not.mpr hp4
    simp [χ, MulChar.ringHomComp_apply, quadraticChar_neg_one_iff_not_isSquare.mpr hn]
  have hc : (Q p).card = (p - 1) / 2 := by
    have hh := square_sum (1 : AddChar (ZMod p) ℂ)
    change (∑ x, χ x * (1 : AddChar (ZMod p) ℂ) x) + _ = _ at hh
    simp [MulChar.sum_eq_zero_of_ne_one hχ, ZMod.card] at hh
    have he : p = 2 * (Q p).card + 1 := by exact_mod_cast hh
    omega
  have hw (k : ZMod p) (hk : k ≠ 0) :
      ‖W (Q p) k‖ ^ 2 = h p ∧ (W (Q p) k).re = -(1 / 2) := by
    let ψ := ZMod.stdAddChar.mulShift k
    have hψ : ψ ≠ 1 := ZMod.isPrimitive_stdAddChar p hk
    have hs : gaussSum χ ψ = 2 * W (Q p) k + 1 := by
      simpa only [AddChar.sum_eq_zero_of_ne_one hψ, add_zero] using square_sum ψ
    have hg := gaussSum_sq hχ ((quadraticChar_isQuadratic (ZMod p)).comp
      (Int.castRingHom ℂ)) (AddChar.IsPrimitive.of_ne_one hψ)
    rw [hs, hneg, ZMod.card, neg_one_mul] at hg
    have hr := congrArg Complex.re hg
    have hn := congrArg norm hg
    rw [norm_pow, norm_neg, Complex.norm_natCast, Complex.sq_norm, Complex.normSq_apply] at hn
    norm_num [pow_two, Complex.mul_re, Complex.mul_im] at hr hn
    have hreal : (W (Q p) k).re = -(1 / 2) := by
      nlinarith [sq_nonneg (2 * (W (Q p) k).re + 1)]
    refine ⟨?_, hreal⟩
    rw [Complex.sq_norm, Complex.normSq_apply, h]
    rw [hreal] at hn ⊢
    linarith
  exact ⟨hc, fun k hk ↦ (hw k hk).1, fun k hk ↦ (hw k hk).2, consecutive_squares hp7⟩

end Helix
