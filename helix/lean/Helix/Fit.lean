import Helix.Experiment
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ}

/-- The excess error along a complex line is a nonnegative square. -/
private theorem fit_square (S : Finset (ZMod p)) (u v : ZMod p → ℂ)
    (hv : 0 < power S v) (a : ℂ) :
    power S (fun j ↦ u j - a * v j) = power S u - ‖dot S v u‖ ^ 2 / power S v +
      power S v * ‖dot S v u / (power S v : ℂ) - a‖ ^ 2 := by
  have he : power S (fun j ↦ u j - a * v j) =
      power S u + ‖a‖ ^ 2 * power S v - 2 * (dot S v u * conj a).re := by
    unfold power dot
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, map_mul,
      sum_mul, Complex.re_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [show u j * (conj a * conj (v j)) = conj (v j) * u j * conj a by ring]
  rw [he, ← Complex.normSq_eq_norm_sq (_ - _), Complex.normSq_sub, Complex.normSq_div,
    Complex.normSq_ofReal, div_mul_eq_mul_div, Complex.div_ofReal,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  dsimp
  field_simp
  ring

variable [Fact p.Prime]

/-- Minimizing the centered coefficient and the intercept separately gives an attained fit. -/
private theorem best_fit (S : Finset (ZMod p)) (hc : 3 ≤ S.card) (k : ZMod p)
    (hk : 0 < lengthSq S k) (y : ZMod p → ℂ) :
    ∃ c a : ℂ, power S (y - signal k c a) =
      power S y - ‖∑ j ∈ S, y j‖ ^ 2 / S.card - score S k y ^ 2 ∧
      ∀ e b : ℂ, power S (y - signal k c a) ≤ power S (y - signal k e b) := by
  have hs : 0 < S.card := by omega
  have hn : (S.card : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hz : ∑ j ∈ S, col S k j = 0 := by
    unfold col
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn, sub_self]
  let μ := (∑ j ∈ S, y j) / (S.card : ℂ)
  let α := dot S (col S k) y / (lengthSq S k : ℂ)
  let E := power S y - ‖∑ j ∈ S, y j‖ ^ 2 / S.card - score S k y ^ 2
  have hfit (c a : ℂ) :
      power S (y - signal k c a) = E + lengthSq S k * ‖α - a‖ ^ 2 +
        (S.card : ℝ) * ‖μ - (c + a * (W S k / S.card))‖ ^ 2 := by
    let u (j : ZMod p) := y j - a * col S k j
    let d := c + a * (W S k / S.card)
    have hm : power S (fun _ ↦ 1) = (S.card : ℝ) := by simp [power]
    have hd : dot S (fun _ ↦ 1) u = ∑ j ∈ S, y j := by
      simp only [dot, u, map_one, one_mul, sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero]
    have he : y - signal k c a = fun j ↦ u j - d * 1 := by
      funext j
      simp only [Pi.sub_apply, signal, u, d, col, W]
      ring
    have hu : power S u = power S y - score S k y ^ 2 +
        lengthSq S k * ‖α - a‖ ^ 2 := by
      unfold score
      rw [div_pow, Real.sq_sqrt hk.le]
      exact fit_square S y (col S k) hk a
    rw [he, fit_square S u (fun _ ↦ 1) (by rw [hm]; positivity) d, hm, hd, hu]
    simp only [E, μ, d, Complex.ofReal_natCast]
    ring
  refine ⟨μ - α * (W S k / S.card), α, ?_, ?_⟩
  · rw [hfit]
    simp [E]
  · intro e b
    rw [hfit, hfit]
    simp only [sub_self, sub_add_cancel, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      add_zero]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

/-- The better affine character fit is exactly the one with greater centered score. -/
theorem favors_iff (S : Finset (ZMod p)) (hc : 3 ≤ S.card)
    (k l : ZMod p) (hk : k ≠ 0) (hl : l ≠ 0) (y : ZMod p → ℂ) :
    favors S k l y ↔ score S k y ≤ score S l y := by
  have hp := (centered_formula S hc).2
  obtain ⟨c, a, he, hm⟩ := best_fit S hc k (hp k hk) y
  obtain ⟨d, b, hf, hn⟩ := best_fit S hc l (hp l hl) y
  have hs (i : ZMod p) : 0 ≤ score S i y := by unfold score; positivity
  rw [← sq_le_sq₀ (hs k) (hs l)]
  constructor
  · rintro ⟨e, f, h⟩
    have ht := (hn e f).trans (h c a)
    rw [hf, he] at ht
    linarith only [ht]
  · intro h
    refine ⟨d, b, fun e f ↦ le_trans ?_ (hm e f)⟩
    rw [hf, he]
    exact sub_le_sub_left h _

end Helix
