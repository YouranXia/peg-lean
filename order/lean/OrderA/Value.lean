import OrderA.ConstantsA
import OrderA.Scalar
import OrderA.Spectrum

noncomputable section
namespace OrderA

/-- A lower threshold for the normalized radius at each gap length. -/
def hurdle (s : ℕ) : ℝ :=
  if s = 1 then 744/1000 else if s = 2 then 883/1000 else if s = 3 then 814/1000
  else if s = 4 then 848/1000 else 831/1000

/-- Both eigenvalues satisfy the recurrence defining the unnormalized difference. -/
private theorem recurrence_gap (n : ℕ) : lam^n * (1-al^n) = 2*p*U n := by
  rw [mul_sub, mul_one, ← mul_pow, lam_al]
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp only [pow_one, U, mul_one]; unfold lam mu; ring
  | more n h₀ h₁ =>
    have hl : lam^2 = 6*lam-4 := by unfold lam; linear_combination p_sq
    have hm : mu^2 = 6*mu-4 := by unfold mu; linear_combination p_sq
    rw [pow_succ lam n, pow_succ mu n] at h₁
    rw [U, pow_add lam n 2, pow_add mu n 2, hl, hm]
    linear_combination 6*h₁ - 4*h₀

/-- The normalized trace difference is positive and rescales to the recurrence formula. -/
theorem exact_gap (r s : ℕ) (hr : 2 ≤ r) (hs : 1 ≤ s) :
    let d := scale r s * (av r + uu s / 2 * dv r) - scale r s * target r s
    0 < d ∧ d = (5 * (2:ℝ)^s - 8 * (-1:ℝ)^s) / 6 * U (r-1) := by
  have hr' : r-1+1 = r := by omega
  have diff : av r + uu s / 2 * dv r - target r s =
      (3*p-5)/240 * (1-al^(r-1)) * (5-2*uu s) := by
    unfold av dv target
    rw [show al^r = al^(r-1)*al by rw [← pow_succ, hr']]
    generalize al^(r-1) = x
    unfold lam mu al
    ring_nf
    simp only [p_sq]
    ring
  dsimp only
  rw [← mul_sub, diff]
  constructor
  · have h₁ : 0 < (3*p-5)/240 := by linarith only [p_lo]
    have h₂ := sub_pos.mpr (pow_lt_one₀ al_pos.le al_lt (by omega : r-1 ≠ 0))
    have h₃ : 0 < 5-2*uu s := by
      have h := yy_pos_rng s (by omega)
      unfold yy at h
      unfold uu
      linarith only [h]
    exact mul_pos (scale_pos r s) (mul_pos (mul_pos h₁ h₂) h₃)
  · have hp : lam*(3*p-5) = 4*p := by unfold lam; linear_combination 3*p_sq
    have hu : (2:ℝ)^s * uu s = 4 * (-1:ℝ)^s := by
      unfold uu
      rw [mul_left_comm, ← mul_pow]
      norm_num
    calc
      _ = lam*(3*p-5) * (lam^(r-1)*(1-al^(r-1))) *
          (5*(2:ℝ)^s - 2*(2^s * uu s)) / 240 := by
        unfold scale
        rw [show lam^r = lam^(r-1)*lam by rw [← pow_succ, hr']]
        ring
      _ = _ := by
        rw [hp, recurrence_gap, hu]
        ring_nf
        rw [p_sq]
        ring

/-- For long gaps the signed correction is at least -1/8. -/
private theorem hurdle_lt (s : ℕ) (hs : 1 ≤ s) :
    hurdle s < (29+5*p)/48 + (5-p)/60 * uu s := by
  by_cases h : 5 ≤ s
  · have hu : -1/8 ≤ uu s := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      have hy := (yy_rng n).1
      unfold yy at hy
      unfold uu
      rw [pow_add]
      linarith only [hy]
    have hh : hurdle s = 831/1000 := by
      simp [hurdle, show s ≠ 1 by omega, show s ≠ 2 by omega, show s ≠ 3 by omega,
        show s ≠ 4 by omega]
    rw [hh]
    linarith only [p_lo, mul_le_mul_of_nonneg_left hu (by linarith [p_hi] : 0 ≤ 5-p)]
  · have h' : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases h' with rfl | rfl | rfl | rfl <;> norm_num [hurdle, uu] <;> linarith only [p_lo]

/-- Evaluating the characteristic polynomial below the larger root gives the strict bound. -/
theorem next_lower (r s : ℕ) (hr : 2 ≤ r) (hs : 1 ≤ s) (v : Word)
    (hc : Counts r s v) (hz : Z v = scale r s * target r s) :
    hurdle s * scale r s < rho v := by
  let a := (29+5*p)/48
  let b := (139-61*p)/48
  let c := (5-p)/60
  let d := (5-2*p)/30
  let L := a + c * uu s
  have hu : uu s ≤ 1 := by
    have h := yy_pos_rng s (by omega)
    unfold yy at h
    unfold uu
    linarith only [h]
  have hl : 0 < al/4 - (b*c+d*a) := by
    unfold al a b c d
    nlinarith only [p_sq, p_lo, p_hi]
  have ha : al/4 - (b*c+d*a) < b*a := by
    unfold al a b c d
    nlinarith only [p_sq, p_lo, p_hi]
  have hd : 0 < d*c := mul_pos (by unfold d; linarith [p_hi]) (by unfold c; linarith [p_hi])
  have hsign : al*uu s/4 < (b+d*uu s)*L := by
    unfold L
    linarith only [ha, mul_nonneg hl.le (sub_nonneg.mpr hu),
      mul_nonneg hd.le (sq_nonneg (uu s))]
  have hdet : (P v).det = scale r s ^ 2 * al^(r-1) * (al*uu s/4) := by
    have he : lam^2 * al = 4 := by rw [sq, mul_assoc, lam_al, lam_mu]
    have hu' : (2:ℝ)^s * uu s = 4 * (-1:ℝ)^s := by
      unfold uu
      rw [mul_left_comm, ← mul_pow]
      norm_num
    rw [det_eq r s v hc]
    calc
      _ = (lam^2*al)^r * ((2:ℝ)^s * (2^s * uu s))/4 := by rw [he, hu']; ring
      _ = _ := by
        unfold scale
        rw [mul_pow, show al^r = al^(r-1)*al by rw [← pow_succ, show r-1+1 = r by omega]]
        ring
  have ht : target r s = L + al^(r-1)*(b+d*uu s) := by
    unfold target L a b c d
    ring
  have hpoly : (L*scale r s)^2 - Z v * (L*scale r s) + (P v).det < 0 := by
    rw [hz, ht, hdet]
    linarith only [mul_pos (mul_pos (sq_pos_of_pos (scale_pos r s)) (pow_pos al_pos (r-1)))
      (sub_pos.mpr hsign)]
  refine lt_trans (mul_lt_mul_of_pos_right (hurdle_lt s hs) (scale_pos r s)) ?_
  change L*scale r s < (Z v + Real.sqrt (Z v^2 - 4*(P v).det))/2
  have hsq : (2*(L*scale r s)-Z v)^2 < Z v^2 - 4*(P v).det := by linarith only [hpoly]
  linarith only [Real.lt_sqrt_of_sq_lt hsq]
end OrderA
