import OneStep
import HeightCoeff

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

namespace Principal
variable {d r : ℝ} {φ : ℝ → ℝ} (h : Principal d r φ)
include h

lemma energy_range : (1/d)^2 ≤ 10*(1-r) ∧ 1-r ≤ 3*(1/d)^2 := by
  have hd := h.dp
  have hw := h.wide
  have hh : 1/d ≤ 1 := by rw [div_le_iff₀ hd];linarith
  have he := sub_pos.mpr h.lt
  have hu := h.toEigen.energy_upper h.pos hw
  have hl := h.toEigen.energy_lower h.pos hw
  have h₁ : (1+2*(1/d))^2 ≤ 9 := by nlinarith [show 0 < 1/d by positivity]
  have h₂ : Real.pi^2*(1/d)^2 ≤ 16 := by
    nlinarith only [mul_le_mul_of_nonneg_right piBounds.2 (sq_nonneg (1/d)),
      pow_le_pow_left₀ (by positivity) hh 2]
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_right h₁ he.le,
      mul_le_mul_of_nonneg_right h₂ he.le,mul_le_mul_of_nonneg_right piBounds.1
      (sq_nonneg (1/d)),he]
  · linarith only [hu,mul_le_mul_of_nonneg_right piBounds.2 (sq_nonneg (1/d)),
      sq_nonneg (1/d)]

lemma surv_by_loss (n : ℕ) : survival n d ≤ 40*d^2*loss n d := by
  have hd := h.dp
  have ht := mul_le_mul_of_nonneg_right h.energy_range.1 (surv_pos hd n).le
  have h₁ : (1/d)^2*survival n d ≤ 40*loss n d := by
    linarith only [ht,(h.loss_lower n).1]
  field_simp at h₁
  linarith only [h₁]

theorem sharp_loss (n : ℕ) :
    |loss n d - Real.pi^2/(6*d^2)*survival n d| ≤
      (500/d^3 + 30000/((n:ℝ)+1))*survival n d := by
  have hd := h.dp
  have hw := h.wide
  have hh : 1/d ≤ 1 := by rw [div_le_iff₀ hd];linarith
  have he := sub_pos.mpr h.lt
  have hs := (surv_pos hd n).le
  have hu := h.toEigen.energy_upper h.pos hw
  have hl := energy_numeric (by positivity) hh hu (h.toEigen.energy_lower h.pos hw)
  have ht : (1-r)^2 ≤ 9*(1/d)^3 := by
    have hpa := pow_le_pow_left₀ he.le h.energy_range.2 2
    linarith only [hpa,mul_le_mul_of_nonneg_left hh (show 0 ≤ (1/d)^3 by positivity)]
  rw [abs_le,show Real.pi^2/(6*d^2) = Real.pi^2*(1/d)^2/6 by ring,
    show 500/d^3 = 500*(1/d)^3 by ring]
  have hb := mul_le_mul_of_nonneg_right ht hs
  have h₀ := mul_nonneg (show 0 ≤ (1/d)^3 by positivity) hs
  constructor
  · linarith only [(h.loss_lower n).2,hb,h₀,mul_le_mul_of_nonneg_right hl hs,
      mul_nonneg (show 0 ≤ 30000/((n:ℝ)+1) by positivity) hs]
  · linarith only [h.loss_upper n,hb,h₀,mul_le_mul_of_nonneg_right hu hs]

lemma calibrated_loss (n : ℕ) :
    |(2*d^2/Real.pi^2)*loss n d - survival n d/3| ≤
      (20000*d + 1200000*d^4/((n:ℝ)+1))*loss n d := by
  have hd := h.dp
  let k := 2*d^2/Real.pi^2
  have hk : 0 ≤ k := by unfold k; positivity
  have hk' : k ≤ d^2 := by
    unfold k
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right piBounds.1 (sq_nonneg d),sq_nonneg d]
  have hid : k*Real.pi^2/(6*d^2) = 1/3 := by unfold k; field_simp; norm_num
  have hid' : (2*d^2/Real.pi^2)*loss n d - survival n d/3 =
      k*(loss n d - Real.pi^2/(6*d^2)*survival n d) := by
    change k*_ - _ = _
    rw [mul_sub,← mul_assoc k,← mul_div_assoc,hid]; ring
  rw [hid',abs_mul,abs_of_nonneg hk]
  refine (mul_le_mul hk' (h.sharp_loss n) (abs_nonneg _) (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.surv_by_loss n)
    (show 0 ≤ 500/d^3 + 30000/((n:ℝ)+1) by positivity)) (sq_nonneg d)).trans_eq ?_
  field_simp
  ring

end Principal
#print axioms Principal.sharp_loss
#print axioms Principal.calibrated_loss

end
end Slit
