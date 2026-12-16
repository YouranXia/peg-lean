import Eigen

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

variable {d r : ℝ} {φ : ℝ → ℝ}

/-- Pairing a slit average with an eigenfunction transfers the operator to that eigenfunction. -/
lemma Eigen.pair (h : Eigen d r φ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0:ℝ)..d, φ x * (∫ y in lo x..hi d x, f y)) =
      2 * r * (∫ x in (0:ℝ)..d, φ x * f x) := by
  rw [symmetric h.dp h.cont hf, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h.dp.le]
  intro x hx
  dsimp only
  rw [h.eqn x hx]
  ring

/-- Positivity on the open interval suffices for strict positivity of the pairing. -/
private lemma Eigen.test_pos (h : Eigen d r φ) (hp : ∀ x ∈ Icc (0:ℝ) d, 0 < φ x)
    {f : ℝ → ℝ} (hf : Continuous f) (hpos : ∀ x ∈ Ioo (0:ℝ) d, 0 < f x) :
    0 < ∫ x in (0:ℝ)..d, φ x * f x := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on ((h.cont.mul hf).intervalIntegrable _ _)
    _ h.dp
  exact fun x hx ↦ mul_pos (hp x ⟨hx.1.le, hx.2.le⟩) (hpos x hx)

/-- A positive subsolution gives a lower bound for the eigenvalue. -/
lemma Eigen.compare (h : Eigen d r φ) (hp : ∀ x ∈ Icc (0:ℝ) d, 0 < φ x)
    {f : ℝ → ℝ} (hf : Continuous f) (hpos : ∀ x ∈ Ioo (0:ℝ) d, 0 < f x)
    {a : ℝ} (hl : ∀ x ∈ Icc (0:ℝ) d, 2 * a * f x ≤ ∫ y in lo x..hi d x, f y) :
    a ≤ r := by
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2 by norm_num)).mp
  apply (mul_le_mul_iff_left₀ (h.test_pos hp hf hpos)).mp
  rw [← h.pair hf, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on h.dp.le
    ((continuous_const.mul (h.cont.mul hf)).intervalIntegrable _ _)
    ((h.cont.mul (avg_c d hf)).intervalIntegrable _ _)
  intro x hx
  dsimp only [Pi.mul_apply]
  rw [mul_left_comm (2 * a) (φ x)]
  exact mul_le_mul_of_nonneg_left (hl x hx) (hp x hx).le

/-- A positive supersolution gives an upper bound for the eigenvalue. -/
lemma Eigen.compare_upper (h : Eigen d r φ) (hp : ∀ x ∈ Icc (0:ℝ) d, 0 < φ x)
    {f : ℝ → ℝ} (hf : Continuous f) (hpos : ∀ x ∈ Ioo (0:ℝ) d, 0 < f x)
    {a : ℝ} (hu : ∀ x ∈ Icc (0:ℝ) d, (∫ y in lo x..hi d x, f y) ≤ 2 * a * f x) :
    r ≤ a := by
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2 by norm_num)).mp
  apply (mul_le_mul_iff_left₀ (h.test_pos hp hf hpos)).mp
  rw [← h.pair hf, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on h.dp.le
    ((h.cont.mul (avg_c d hf)).intervalIntegrable _ _)
    ((continuous_const.mul (h.cont.mul hf)).intervalIntegrable _ _)
  intro x hx
  dsimp only [Pi.mul_apply]
  rw [mul_left_comm (2 * a) (φ x)]
  exact mul_le_mul_of_nonneg_left (hu x hx) (hp x hx).le

#print axioms Eigen.pair
#print axioms Eigen.compare
#print axioms Eigen.compare_upper
end
end Slit
