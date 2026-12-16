import Scale

set_option autoImplicit false
namespace Slit

/-- A uniform lower bound combining the horizontal and vertical confinement costs. -/
theorem combine_low {a K v : ℝ} (ha : 0 < a) (hK : 0 < K) (hv : 0 < v) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n d H V : ℝ), 0 ≤ n → 1 ≤ d →
      a * (n / d ^ 3) ≤ H → v * min (d ^ 2) n ≤ V →
      |H - A * (n / d ^ 2)| ≤ K * (d + n / d ^ 3) →
      c * (n / d ^ 2 + min (d ^ 2) n) ≤ H + V := by
  have hA := Apos
  let C := (1 + K * (1 / v + 1 / a)) / A
  have hC : 0 < C := by unfold C; positivity
  have hden : 0 < C + (1 / v + 1 / v) := by positivity
  refine ⟨_, inv_pos.mpr hden, ?_⟩
  intro n d H V hn hd hhor hver herr
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hH : 0 ≤ H := le_trans (by positivity) hhor
  have hV : 0 ≤ V := (mul_nonneg hv.le (le_min (sq_nonneg d) hn)).trans hver
  have hmin : min (d ^ 2) n ≤ 1 / v * (H + V) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hv, mul_comm]
    exact hver.trans (le_add_of_nonneg_left hH)
  rw [inv_mul_le_iff₀ hden, add_mul, add_mul (1 / v)]
  rcases le_total (d ^ 2) n with hdn | hnd
  · have hdv : d ≤ 1 / v * (H + V) := by
      rw [min_eq_left hdn] at hmin
      exact le_trans (by nlinarith only [hd]) hmin
    have hna : n / d ^ 3 ≤ 1 / a * (H + V) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ ha, mul_comm]
      exact hhor.trans (le_add_of_nonneg_right hV)
    have hmain : n / d ^ 2 ≤ C * (H + V) := by
      unfold C
      rw [div_mul_eq_mul_div, le_div_iff₀ hA]
      have he := mul_le_mul_of_nonneg_left (add_le_add hdv hna) hK.le
      linarith only [(abs_le.mp herr).1, he, hV]
    linarith only [hmain, hmin, le_min (sq_nonneg d) hn]
  · have hsmall : n / d ^ 2 ≤ min (d ^ 2) n := by
      rw [min_eq_right hnd]
      exact div_le_self hn (one_le_pow₀ hd)
    linarith only [hsmall, hmin, mul_nonneg hC.le (add_nonneg hH hV)]

#print axioms combine_low
end Slit
