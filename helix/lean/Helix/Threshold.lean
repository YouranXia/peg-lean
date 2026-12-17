import Helix.Fourier
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix


private theorem root_gap (u : ℝ) (hu : 11 ≤ u) :
    (u-2)*(u+1)*Real.sqrt u + 11/2 < u*(u-3)*Real.sqrt (u+13/2) := by
  have hu0 : 0 < u := by linarith
  have hb : 0 < u - 3 := by linarith
  have he := Real.sq_sqrt hu0.le
  have hf := Real.sq_sqrt (show 0 ≤ u+13/2 by positivity)
  have h1 : 30 ≤ 5*u + 55 - 22*Real.sqrt u := by
    nlinarith [sq_nonneg (5 * Real.sqrt u - 11)]
  have h2 : 15 * u^2 < u^2 / 2 * ((5*u-54)*u+109-22*Real.sqrt u) := by
    have hl : 30 < (5*u-54)*u+109-22*Real.sqrt u := by nlinarith
    nlinarith only [mul_lt_mul_of_pos_left hl (show 0 < u^2 by positivity)]
  have hd : 0 ≤ 11 * (u+2) * Real.sqrt u := by positivity
  have h3 : (u*(u-3)*Real.sqrt (u+13/2))^2 -
      ((u-2)*(u+1)*Real.sqrt u+11/2)^2 =
      u^2 / 2 * ((5*u-54)*u+109-22*Real.sqrt u) -
        4*u + 11*(u+2)*Real.sqrt u - 121/4 := by
    linear_combination (u*(u-3))^2 * hf - ((u-2)*(u+1))^2 * he
  have ge : 4*u + 121/4 < 15 * u^2 := by nlinarith
  apply lt_of_pow_lt_pow_left₀ (n := 2) (by positivity)
  linarith only [ge, h2, hd, h3]

theorem large_gap {p : ℕ} (hp : 11 ≤ p) {x : ℝ}
    (hx : 0 ≤ x) (hm : x ≤ m p) (hl : h p + 11/8 ≤ x^2) :
    ((p:ℝ)-2) * h p * Real.sqrt p <
      h p - x^2 + (((p:ℝ)-2) * m p - 1) * x := by
  have hr : (11:ℝ) ≤ p := by exact_mod_cast hp
  have hr' := root_gap p hr
  let y := Real.sqrt ((p:ℝ) + 13/2) / 2
  have he : y^2 = h p + 11/8 := by
    unfold y h
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  have hy : y ≤ x := by nlinarith
  have hs : x + y ≤ ((p:ℝ)-2) * m p - 1 := by
    unfold m at *
    nlinarith
  have heq : h p - y^2 + (((p:ℝ)-2)*m p-1)*y - ((p:ℝ)-2)*h p * Real.sqrt p =
      ((p:ℝ)*(p-3:ℝ)*Real.sqrt ((p:ℝ)+13/2) -
        ((p:ℝ)-2)*(p+1:ℝ)*Real.sqrt p-11/2) / 4 := by
    rw [he]
    unfold h m y
    ring
  linarith only [heq,hr',mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hs)]

theorem small_gap {x : ℝ} (hm : x ≤ m 7) (hl : 15 / 7 ≤ x) :
    ((7:ℝ)-2) * h 7 * Real.sqrt 7 <
      h 7 - x^2 + (((7:ℝ)-2) * m 7 - 1) * x := by
  have hs : Real.sqrt 7 ≤ 8/3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  norm_num [m,h] at hm ⊢
  nlinarith

end Helix
