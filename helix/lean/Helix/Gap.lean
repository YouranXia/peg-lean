import Helix.Fourier
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]

/-- Nonflat half-size sets have a nonzero Fourier peak separated from the mean. -/
theorem spectral_gap (hp7 : 7 ≤ p) (hp4 : p % 4 = 3) (S : Finset (ZMod p))
    (hc : S.card = (p-1)/2) (hn : ¬ Flat S) :
    ∃ t : ZMod p, t ≠ 0 ∧ h p + 11 / 8 ≤ ‖W S t‖ ^ 2 := by
  by_contra! hsmall
  have hp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hq : ((p / 4 : ℕ) : ℝ) = ((p : ℝ) - 3) / 4 := by
    have he : 4 * ((p / 4 : ℕ) : ℝ) + 3 = p := by
      exact_mod_cast (show 4 * (p / 4) + 3 = p by omega)
    linarith
  let N (d : ZMod p) := (S.filter fun j ↦ j + d ∈ S).card
  let w (k : ZMod p) : ℝ := h p + 11 / 8 - ‖W S k‖ ^ 2 +
    if k = 0 then (p : ℝ) * (p / 4 : ℕ) else 0
  let C (d : ZMod p) : ℝ := (if d = 0 then (p : ℝ) * (h p + 11 / 8) else 0) +
    (p : ℝ) * (((p / 4 : ℕ) : ℝ) - N d)
  have w0 : w 0 = 11 / 8 := by
    simp only [w, if_pos, W_zero, Complex.norm_natCast, size hp7 hc, hq, m, h]
    ring
  have C0 : C 0 = (p : ℝ) * (11 / 8) := by
    have hn0 : N 0 = S.card := by
      simp only [N, add_zero]
      rw [filter_eq_self.mpr (fun _ hj ↦ hj)]
    simp only [C, if_pos, hn0, size hp7 hc, hq, m, h]
    ring
  have hw (k : ZMod p) : 0 ≤ w k := by
    by_cases hk : k = 0
    · rw [hk, w0]
      norm_num
    · simp only [w, if_neg hk, add_zero]
      exact sub_nonneg.mpr (hsmall k hk).le
  have fourier (d : ZMod p) :
      (∑ k : ZMod p, (w k : ℂ) * ZMod.stdAddChar (k * d)) = (C d : ℂ) := by
    have energySum : (∑ k : ZMod p, ((‖W S k‖ ^ 2 : ℝ) : ℂ) * ZMod.stdAddChar (k * d)) =
        (N d : ℂ) * p := by
      calc
        _ = ∑ k : ZMod p, ∑ j ∈ S, conj (W S k) * ZMod.stdAddChar (k * (j + d)) := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
          simp only [W, mul_add, AddChar.map_add_eq_mul, mul_sum, sum_mul, mul_assoc]
        _ = _ := by
          rw [sum_comm]
          simp_rw [inversion]
          rw [← sum_filter]
          simp [N]
    simp only [w, Complex.ofReal_add, Complex.ofReal_sub, apply_ite Complex.ofReal,
      Complex.ofReal_zero, add_mul, sub_mul, ite_mul, zero_mul, sum_add_distrib,
      sum_sub_distrib, ← mul_sum, ortho, energySum, sum_ite_eq', mem_univ, if_true,
      AddChar.map_zero_eq_one, mul_one]
    by_cases hd : d = 0 <;> simp [C, hd] <;> ring
  have realF (d : ZMod p) :
      (∑ k : ZMod p, w k * (ZMod.stdAddChar (k * d)).re) = C d := by
    simpa [Complex.re_sum] using congrArg Complex.re (fourier d)
  have bound (d : ZMod p) (r : ℝ) :
      0 ≤ C (2 * d) + (1 + 2 * r ^ 2) * C 0 - 4 * r * C d := by
    rw [← realF, ← realF, ← realF]
    simp only [mul_zero, AddChar.map_zero_eq_one, Complex.one_re, mul_one,
      mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_nonneg fun k _ ↦ ?_
    have hu : Complex.normSq (ZMod.stdAddChar (k * d)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, ZMod.stdAddChar_apply, Circle.norm_coe, one_pow]
    rw [Complex.normSq_apply] at hu
    rw [show k * (2 * d) = k * d + k * d by ring,
      AddChar.map_add_eq_mul, Complex.mul_re]
    apply le_trans (mul_nonneg (hw k)
      (show 0 ≤ 2 * ((ZMod.stdAddChar (k * d)).re - r) ^ 2 by positivity))
    exact le_of_eq (by linear_combination w k * hu)
  have flip (d : ZMod p) (hd : C d ≠ 0) : 0 < C (2 * d) := by
    by_cases hdz : d = 0
    · rw [hdz, mul_zero, C0]
      positivity
    have cd : C d = (p : ℝ) * (((p / 4 : ℕ) : ℝ) - N d) := by simp [C, hdz]
    have hd' : N d ≠ p / 4 := by
      intro he
      apply hd
      rw [cd, he, sub_self, mul_zero]
    rcases lt_or_gt_of_ne hd' with hlt | hgt
    · have he : (N d : ℝ) + 1 ≤ (p / 4 : ℕ) := by exact_mod_cast hlt
      linarith only [bound d (3 / 4), cd, C0, hp, mul_le_mul_of_nonneg_left he hp.le]
    · have he : ((p / 4 : ℕ) : ℝ) + 1 ≤ N d := by exact_mod_cast hgt
      linarith only [bound d (-3 / 4), cd, C0, hp, mul_le_mul_of_nonneg_left he hp.le]
  have htwo : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  let A := univ.filter fun d ↦ C d ≠ 0
  have nn (d : ZMod p) : 0 ≤ C d := by
    by_cases hd : C d = 0
    · exact hd.ge
    have mapA : Set.MapsTo (fun j ↦ 2 * j) (A : Set (ZMod p)) A := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (flip j (mem_filter.mp hj).2).ne'⟩
    have inj : Function.Injective (fun j : ZMod p ↦ 2 * j) := fun _ _ ↦ mul_left_cancel₀ htwo
    obtain ⟨j, hj, rfl⟩ := surjOn_of_injOn_of_card_le _ mapA inj.injOn le_rfl
      (show d ∈ A from mem_filter.mpr ⟨mem_univ _, hd⟩)
    exact (flip j (mem_filter.mp hj).2).le
  have inv (t : ZMod p) :
      (∑ d : ZMod p, (C d : ℂ) * ZMod.stdAddChar (d * -t)) = (w t : ℂ) * p := by
    simp_rw [← fourier, sum_mul, mul_assoc, ← AddChar.map_add_eq_mul,
      show ∀ k d : ZMod p, k * d + d * -t = d * (k - t) from fun k d ↦ by ring]
    rw [sum_comm]
    simp_rw [← mul_sum, ortho, sub_eq_zero]
    simp
  have total : ∑ d : ZMod p, C d = C 0 := by
    have e := congrArg Complex.re (inv 0)
    simp [Complex.re_sum, AddChar.map_zero_eq_one, w0] at e
    rw [e, C0]
    ring
  have hz : ∑ d ∈ univ.erase (0 : ZMod p), C d = 0 := by
    linarith only [total, sum_erase_add _ C (mem_univ (0 : ZMod p))]
  apply hn
  intro t ht
  have e := inv t
  rw [sum_eq_single (0 : ZMod p)] at e
  · have he := congrArg Complex.re e
    simp [AddChar.map_zero_eq_one, C0] at he
    have ew : w t = 11 / 8 := mul_right_cancel₀ hp.ne' (by linarith only [he])
    simp only [w, if_neg ht, add_zero] at ew
    linarith
  · intro d _ hd
    have ed := (sum_eq_zero_iff_of_nonneg (fun d _ ↦ nn d)).mp hz d
      (mem_erase.mpr ⟨hd, mem_univ _⟩)
    simp [ed]
  · simp

end Helix
