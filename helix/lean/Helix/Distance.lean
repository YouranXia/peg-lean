import Helix.Experiment
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]

/-- A scalar of prescribed norm attaining the real-part bound, including at zero. -/
private theorem match_phase (z : ℂ) (r : ℝ) (hr : 0 < r) :
    ∃ b : ℂ, ‖b‖ = r ∧ (conj b * z).re = r * ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨r, by simp [abs_of_pos hr], by simp [hz]⟩
  have hn := norm_pos_iff.mpr hz
  refine ⟨↑(r / ‖z‖) * z, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hr hn),
      div_mul_cancel₀ _ hn.ne']
  · rw [map_mul, Complex.conj_ofReal, mul_assoc, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp

omit [Fact p.Prime] in
/-- The sampled squared distance in terms of the real part of the correlation. -/
private theorem power_diff (S : Finset (ZMod p)) (A B : ZMod p → ℂ) :
    power S (A - B) = power S A + power S B - 2 * (dot S B A).re := by
  simp only [power, dot, Pi.sub_apply, Complex.re_sum, Complex.sq_norm, Complex.normSq_sub,
    ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [mul_comm (A j)]

/-- A tie is attained halfway between two equal-length, phase-aligned centered columns. -/
theorem pair_distance (S : Finset (ZMod p)) (hc : 3 ≤ S.card)
    (k l : ZMod p) (hk : k ≠ 0) (hl : l ≠ 0) (c a : ℂ) (ha : ‖a‖ = 1) :
    IsLeast {v : ℝ | ∃ y : ZMod p → ℂ, score S k y ≤ score S l y ∧
      power S (y - signal k c a) / (S.card:ℝ) = v} (columnCost S k l) := by
  have hs : 0 < S.card := by omega
  have hm : (S.card : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hK := (centered_formula S hc).2 k hk
  have hL := (centered_formula S hc).2 l hl
  have hk' := Real.sqrt_pos.mpr hK
  have hl' := Real.sqrt_pos.mpr hL
  let r := Real.sqrt (lengthSq S k) / Real.sqrt (lengthSq S l)
  have hr : 0 < r := div_pos hk' hl'
  let X : ZMod p → ℂ := fun j ↦ a * col S k j
  let Y (b : ℂ) : ZMod p → ℂ := fun j ↦ b * col S l j
  let d := c + a * W S k / S.card
  have shift (z : ZMod p → ℂ) :
      power S ((fun j ↦ d + z j) - signal k c a) = power S (z - X) := by
    have he : signal k c a = fun j ↦ d + X j := by
      funext j
      simp only [signal, d, X, col, W]
      ring
    rw [he]
    simp [power]
  have scale (b : ℂ) (U V : ZMod p → ℂ) :
      dot S (fun j ↦ b * U j) V = conj b * dot S U V := by
    simp only [dot, map_mul, mul_assoc, mul_sum]
  have flip (U V : ZMod p → ℂ) : conj (dot S U V) = dot S V U := by
    simp only [dot, map_sum, map_mul, starRingEnd_self_apply, mul_comm]
  have diag (U : ZMod p → ℂ) : dot S U U = ↑(power S U) := by
    simp only [dot, power, Complex.ofReal_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  have hX : power S X = lengthSq S k := by
    simp [power, lengthSq, X, ha]
  have hY (b : ℂ) (hb : ‖b‖ = r) : power S (Y b) = power S X := by
    rw [hX]
    simp only [power, Y, norm_mul, mul_pow, hb, ← mul_sum]
    change r ^ 2 * lengthSq S l = lengthSq S k
    rw [div_pow, Real.sq_sqrt hK.le, Real.sq_sqrt hL.le, div_mul_cancel₀ _ hL.ne']
  have compare (b : ℂ) (hb : ‖b‖ = r) (z : ZMod p → ℂ) :
      score S k (fun j ↦ d + z j) ≤ score S l (fun j ↦ d + z j) ↔
        ‖dot S X z‖ ≤ ‖dot S (Y b) z‖ := by
    have hshift (i : ZMod p) : dot S (col S i) (fun j ↦ d + z j) = dot S (col S i) z := by
      have hsum : ∑ j ∈ S, col S i j = 0 := by
        rw [show (∑ j ∈ S, col S i j) = W S i - S.card * (W S i / S.card) by
          simp only [col, W, sum_sub_distrib, sum_const, nsmul_eq_mul]]
        field_simp
        ring
      simp only [dot, mul_add, sum_add_distrib, ← sum_mul, ← map_sum, hsum, map_zero,
        zero_mul, zero_add]
    simp only [score, hshift, X, Y, scale, norm_mul, Complex.norm_conj, ha, hb, one_mul]
    rw [div_le_div_iff₀ hk' hl', div_mul_eq_mul_div, le_div_iff₀ hl',
      mul_comm _ (Real.sqrt (lengthSq S k))]
  have value : columnCost S k l =
      (power S X - r * ‖dot S (col S l) X‖) / 2 / (S.card : ℝ) := by
    have he : ‖dot S (col S l) X‖ = ‖innerC S k l‖ := by
      rw [← Complex.norm_conj (dot S (col S l) X), flip, scale, norm_mul,
        Complex.norm_conj, ha, one_mul]
      rfl
    rw [columnCost, he, hX, Real.sqrt_mul hK.le]
    dsimp [r]
    field_simp
    ring_nf
    rw [Real.sq_sqrt hK.le]
  rw [value]
  constructor
  · obtain ⟨b, hb, he⟩ := match_phase (dot S (col S l) X) r hr
    let z : ZMod p → ℂ := fun j ↦ (X j + Y b j) / 2
    refine ⟨fun j ↦ d + z j, (compare b hb z).mpr ?_, ?_⟩
    · have mid (U : ZMod p → ℂ) : dot S U z = (dot S U X + dot S U (Y b)) / 2 := by
        simp only [z, dot, mul_div_assoc', mul_add, ← sum_div, sum_add_distrib]
      rw [mid, mid, diag, diag, hY b hb, ← Complex.norm_conj ((_ + dot S X (Y b)) / 2)]
      simp only [map_div₀, map_add, Complex.conj_ofReal, flip, map_ofNat, add_comm, le_refl]
    · rw [shift]
      have hmid : power S (z - X) = power S (X - Y b) / 4 := by
        rw [power, power, sum_div]
        apply sum_congr rfl
        intro j _
        simp only [Pi.sub_apply, z]
        rw [show (X j + Y b j) / 2 - X j = -(X j - Y b j) / 2 by ring,
          norm_div, norm_neg, div_pow]
        norm_num
      rw [hmid, power_diff, hY b hb, scale, he]
      ring
  · rintro v ⟨y, hy, rfl⟩
    let z : ZMod p → ℂ := fun j ↦ y j - d
    have ey : y = fun j ↦ d + z j := by funext j; simp [z]
    obtain ⟨b, hb, he⟩ := match_phase (dot S (col S l) z) r hr
    rw [ey, compare b hb z] at hy
    rw [ey, shift]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg S.card)
    have h₁ : (dot S X z).re ≤ (dot S (Y b) z).re := by
      refine (Complex.re_le_norm _).trans (hy.trans ?_)
      rw [scale, norm_mul, Complex.norm_conj, hb, he]
    have h₂ := Complex.re_le_norm (dot S (Y b) X)
    rw [scale, norm_mul, Complex.norm_conj, hb] at h₂
    have ht : power S (X - Y b) ≤ 2 * (power S (z - X) + power S (z - Y b)) := by
      simp only [power, ← sum_add_distrib, mul_sum, Pi.sub_apply]
      apply sum_le_sum
      intro j _
      have h := norm_sub_le (z j - Y b j) (z j - X j)
      rw [show z j - Y b j - (z j - X j) = X j - Y b j by ring] at h
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,
        sq_nonneg (‖z j - X j‖ - ‖z j - Y b j‖)]
    rw [power_diff, power_diff, power_diff, hY b hb, scale] at ht
    rw [power_diff]
    linarith only [h₁, h₂, ht]

end Helix
