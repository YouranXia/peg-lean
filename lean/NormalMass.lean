import BoxFubini
import LossRate

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

def density (d r : ℝ) (n : ℕ) (x : ℝ) := mass n d x / (2*r)^n
def flow (d r : ℝ) (n : ℕ) := (denom n d - denom (n+1) d/2)/(2*r)^n
def defect (d : ℝ) (f : ℝ → ℝ) (x : ℝ) := clip d f x - boxMean (clip d f) x
def budget (d r : ℝ) (n : ℕ) := flow d r n + flow d r (n-1) + (if n=0 then 1 else 0)

lemma density_c (d r : ℝ) (n : ℕ) : Continuous (density d r n) := (mass_c _ _).div_const _

variable {d r : ℝ} {φ : ℝ → ℝ} (h : Principal d r φ)
lemma mean_density {x : ℝ} (hd : 0 < d) (hx : x ∈ Icc 0 d) (r : ℝ) (n : ℕ) :
    boxMean (clip d (density d r n)) x = mass (n+1) d x / (2*r)^n / 2 := by
  rw [boxMean_eq hd hx]
  unfold density
  rw [intervalIntegral.integral_div]
  rfl

include h
lemma Principal.density_pos (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 d) : 0 < density d r n x := by
  have hr := h.rp
  exact div_pos (mass_pos _ h.dp hx) (by positivity)

lemma Principal.defect_nonneg (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 d) :
    0 ≤ defect d (density d r n) x := by
  have hr := h.rp
  rw [defect,mean_density h.dp hx,clip,indicator_of_mem hx,density]
  have he := div_le_div_of_nonneg_right (mass_next_le n h.dp x hx) (show 0 ≤ (2*r)^n by positivity)
  rw [mul_div_assoc] at he
  linarith only [he]

lemma Principal.flow_nn (n : ℕ) : 0 ≤ flow d r n := by
  have hr := h.rp
  exact div_nonneg (by linarith only [denom_next h.dp n]) (by positivity)
lemma Principal.budget_nn (n : ℕ) : 0 ≤ budget d r n := by
  unfold budget
  have := h.flow_nn n
  have := h.flow_nn (n-1)
  split <;> linarith [h.flow_nn n]

lemma Principal.flow_int (n : ℕ) :
    (∫ x in (0:ℝ)..d, defect d (density d r n) x) = flow d r n := by
  have hp := h.dp
  calc
    _ = ∫ x in (0:ℝ)..d, density d r n x - mass (n+1) d x / (2*r)^n / 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hp.le] at hx
      rw [defect,mean_density hp hx,clip,indicator_of_mem hx]
    _ = _ := by
      rw [intervalIntegral.integral_sub ((density_c _ _ _).intervalIntegrable _ _)
        (by apply Continuous.intervalIntegrable;exact ((mass_c _ _).div_const _).div_const _)]
      unfold flow density denom
      rw [intervalIntegral.integral_div,intervalIntegral.integral_div,intervalIntegral.integral_div]
      ring

#print axioms Principal.flow_int

end
end Slit
