import UpperTest
import WeightedAvg
import TrigBound

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

open Real

variable {d r : ℝ} {φ : ℝ → ℝ}

/-- Comparison at the two physical wavelengths d and d+2. -/
theorem Eigen.sinc_bounds (h : Eigen d r φ) (hp : ∀ x ∈ Icc 0 d, 0 < φ x) (hd : 1 ≤ d) :
    sin (π/d)/(π/d) ≤ r ∧ r ≤ sin (π/(d+2))/(π/(d+2)) := by
  have hd' := h.dp
  have hl : 0 < π/d := by positivity
  have hu : 0 < π/(d+2) := by positivity
  constructor
  · apply h.compare hp (f:=fun x ↦ sin (π/d*x)) (by fun_prop) _ (fun _ ↦ sine_sub hd)
    intro x hx
    apply sin_pos_of_pos_of_lt_pi (mul_pos hl hx.1)
    exact (mul_lt_mul_of_pos_left hx.2 hl).trans_eq (div_mul_cancel₀ _ hd'.ne')
  · apply h.compare_upper hp (f:=fun x ↦ sin (π/(d+2)*(x+1))) (by fun_prop) _
      (fun _ ↦ sine_super hd')
    intro x hx
    apply sin_pos_of_pos_of_lt_pi (mul_pos hu (by linarith [hx.1]))
    exact (mul_lt_mul_of_pos_left (by linarith [hx.2] : x+1 < d+2) hu).trans_eq
      (div_mul_cancel₀ _ (by positivity))

theorem Eigen.energy_upper (h : Eigen d r φ) (hp : ∀ x ∈ Icc 0 d, 0 < φ x) (hd : 1 ≤ d) :
    6*(1-r) ≤ π^2*(1/d)^2 := by
  have hd' := h.dp
  have he := (sinc_lower (show 0 < π/d by positivity)).trans (h.sinc_bounds hp hd).1
  rw [show π^2*(1/d)^2 = (π/d)^2 by ring]
  linarith only [he]

lemma sinc_loss {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) :
    t^2 ≤ (6+2*t^2)*(1-sin t/t) := by
  have hu := sinc_upper ht ht2
  have hs : t^2 ≤ 4 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ 6+2*t^2 by positivity),
    mul_le_mul_of_nonneg_right hs (sq_nonneg t),sq_nonneg t]

/-- The lower half of the eigenvalue sandwich follows directly from
the shifted sine. It does not require Poincaré or Plancherel. -/
theorem Eigen.energy_lower (h : Eigen d r φ) (hp : ∀ x ∈ Icc 0 d, 0 < φ x) (hd : 1 ≤ d) :
    π^2*(1/d)^2*(1-2*(1-r)) ≤ (1+2*(1/d))^2*(6*(1-r)) := by
  have hd' := h.dp
  have ht : 0 < π/(d+2) := by positivity
  have ht2 : π/(d+2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pi_lt_four]
  have hb := (sinc_loss ht ht2).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (h.sinc_bounds hp hd).2 1) (by positivity))
  have h₁ : (π/(d+2))^2*(1-2*(1-r)) ≤ 6*(1-r) := by linarith only [hb]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (1+2*(1/d)))
  rw [← mul_assoc, show (1+2*(1/d))^2*(π/(d+2))^2=π^2*(1/d)^2 by
    field_simp] at h₂
  exact h₂

theorem Eigen.strict (h : Eigen d r φ) (hp : ∀ x ∈ Icc 0 d, 0 < φ x) (hd : 1 ≤ d) :
    r < 1 := by
  have hd' := h.dp
  have ht : 0 < π/(d+2) := by positivity
  apply (h.sinc_bounds hp hd).2.trans_lt
  rw [div_lt_iff₀ ht,one_mul]
  exact sin_lt ht

#print axioms Eigen.energy_upper
#print axioms Eigen.energy_lower
#print axioms Eigen.strict
end
end Slit
