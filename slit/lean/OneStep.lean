import SurvivalSteps

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

namespace Principal
variable {d r : ℝ} {φ : ℝ → ℝ} (h : Principal d r φ)

include h
lemma loss_pair (j : ℕ) :
    (1-r^2)*survival (2*j) d ≤ loss (2*j) d + loss (2*j+1) d ∧
      loss (2*j) d + loss (2*j+1) d ≤
        2*((1-r) + 128 / ((j:ℝ)+1)) * survival (2*j) d := by
  have hp := (surv_pos h.dp (2*j)).le
  have he : loss (2*j) d + loss (2*j+1) d =
      (1-ratio d j/4)*survival (2*j) d := by
    unfold loss
    rw [show 2*j+1+1 = 2*(j+1) by omega,surv_ratio h.dp]
    ring
  rw [he]
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith only [h.top j]) hp
  · apply mul_le_mul_of_nonneg_right _ hp
    have hq := h.ratio_error j
    rw [show 1024/((j:ℝ)+1) = 8*(128/((j:ℝ)+1)) by ring] at hq
    linarith only [hq,sq_nonneg (1-r)]

lemma loss_lower (n : ℕ) :
    (1-r)/4 * survival n d ≤ loss n d ∧
    ((1-r)-2*(1-r)^2) * survival n d ≤ loss n d := by
  obtain ⟨j,hj,hj'⟩ : ∃ j, n ≤ 2*j ∧ 2*j ≤ n+1 := ⟨(n+1)/2,by omega⟩
  have hp := h.dp
  have he := sub_pos.mpr h.lt
  have hv : 0 ≤ 1-r^2 := by nlinarith only [h.lt,h.half]
  have ha := (h.loss_pair j).1
  have hb := mul_le_mul_of_nonneg_left (surv_mono hp hj') hv
  have h₁ : (1-r^2)*(survival n d - loss n d) ≤ 2*loss n d := by
    rw [show survival n d - loss n d = survival (n+1) d by unfold loss; ring]
    linarith only [hb,ha,loss_mono hp hj,loss_mono hp (show n ≤ 2*j+1 by omega)]
  have h₂ := mul_le_mul_of_nonneg_right
    (show 1-r ≤ 1-r^2 by nlinarith only [h.lt,h.half]) (surv_pos hp (n+1)).le
  have h₃ := mul_le_mul_of_nonneg_left (surv_half h.wide n) he.le
  constructor
  · linarith only [h₂,h₃,hb,ha,loss_mono hp hj,loss_mono hp (show n ≤ 2*j+1 by omega)]
  · by_cases hu : loss n d ≤ (1-r)*survival n d
    · linarith only [h₁,mul_le_mul_of_nonneg_left hu hv,
        mul_nonneg (pow_nonneg he.le 3) (surv_pos hp n).le,
        mul_nonneg (sq_nonneg (1-r)) (surv_pos hp n).le]
    · linarith only [hu,mul_nonneg (sq_nonneg (1-r)) (surv_pos hp n).le]

set_option maxHeartbeats 600000 in
lemma loss_upper (n : ℕ) :
    loss n d ≤ ((1-r)+48*(1-r)^2 + 30000 / ((n:ℝ)+1))*survival n d := by
  have hp := h.dp
  have he := sub_pos.mpr h.lt
  have hs := surv_pos hp n
  by_cases hn : 2 ≤ n
  · obtain ⟨j,hj,hj'⟩ : ∃ j, 2*j+2 ≤ n ∧ n ≤ 2*j+3 := ⟨(n-2)/2,by omega⟩
    let a := 128 / ((j:ℝ)+1)
    have ha : 0 ≤ a := by unfold a; positivity
    have ht : a ≤ 512/((n:ℝ)+1) := by
      unfold a
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hb : (n:ℝ) ≤ 2*(j:ℝ)+3 := by exact_mod_cast hj'
      linarith only [hb,Nat.cast_nonneg (α:=ℝ) j]
    have h8 : survival (2*j) d ≤ 8*survival n d := by
      linarith only [surv_half h.wide (2*j),surv_half h.wide (2*j+1),
        surv_half h.wide (2*j+2),surv_mono hp hj']
    have hq := (h.loss_pair j).2
    have h₁ := loss_mono hp (show 2*j ≤ n by omega)
    have h₂ := loss_mono hp (show 2*j+1 ≤ n by omega)
    have h₃ : survival (2*j) d - survival n d ≤ 3*loss (2*j) d := by
      have ht₁ := loss_mono hp (show 2*j ≤ 2*j+1 by omega)
      have ht₂ := loss_mono hp (show 2*j ≤ 2*j+2 by omega)
      unfold loss at *
      linarith only [ht₁,ht₂,surv_mono hp hj']
    have h₄ : survival (2*j) d - survival n d ≤ 48*((1-r)+a)*survival n d := by
      linarith only [h₃,hq,loss_nonneg hp (2*j+1),
        mul_le_mul_of_nonneg_left h8 (add_nonneg he.le ha)]
    have h₅ : 32*a ≤ 30000 / ((n:ℝ)+1) := by
      rw [show 30000/((n:ℝ)+1)=30000*(1/((n:ℝ)+1)) by ring]
      rw [show 512/((n:ℝ)+1)=512*(1/((n:ℝ)+1)) by ring] at ht
      linarith only [ht,ha]
    change _ ≤ 2*((1-r)+a)*survival (2*j) d at hq
    linarith only [h₁,h₂,hq,mul_le_mul_of_nonneg_left h₄ he.le,
      mul_le_mul_of_nonneg_left h8 ha,mul_le_mul_of_nonneg_right h₅ hs.le,
      mul_le_mul_of_nonneg_right h.half (mul_nonneg ha hs.le)]
  · have hm : (1:ℝ) ≤ 30000/((n:ℝ)+1) := by
      rw [le_div_iff₀ (by positivity)]
      have ht : (n:ℝ) < 2 := by exact_mod_cast (not_le.mp hn)
      linarith
    unfold loss
    linarith only [surv_pos hp (n+1),mul_le_mul_of_nonneg_right hm hs.le,
      mul_nonneg he.le hs.le,mul_nonneg (sq_nonneg (1-r)) hs.le]

end Principal
#print axioms Principal.loss_lower
#print axioms Principal.loss_upper

end
end Slit
