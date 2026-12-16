import CubicTest
import OddOrder

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- On the upper half, the cubic dominates the centered coordinate times the width. -/
private lemma cubic_bounds {d x : ℝ} (hd : 2 ≤ d) (hx : x ∈ Icc (d / 2) d) :
    mid d x * d ≤ cubic d x ∧ cubic d x ≤ d * d ^ 2 := by
  have hm : 0 ≤ mid d x := sub_nonneg.mpr hx.1
  have hu : mid d x ≤ d / 2 := by unfold mid; linarith [hx.2]
  unfold cubic
  constructor
  · apply mul_le_mul_of_nonneg_left _ hm
    linarith only [pow_le_pow_left₀ hm hu 2]
  · calc
      _ ≤ mid d x * d ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hm
        exact (sub_le_self _ (sq_nonneg _)).trans
          (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg d)

/-- The centered coordinate decays under iteration relative to the cubic supersolution. -/
theorem odd_iterate {d : ℝ} (hd : 2 ≤ d) (n : ℕ) :
    ∀ x ∈ Icc 0 d, |evolve d (mid d) n x| ≤ (2 * oddRate d) ^ n * d ^ 2 := by
  have hp : 0 < d := by linarith
  have hr : 0 ≤ 2 * oddRate d := by
    unfold oddRate
    refine mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)
    apply (div_le_one (by positivity : 0 < (d / 2 + 1) ^ 2)).mpr
    nlinarith [sq_nonneg d]
  have ho (k : ℕ) : ∀ x ∈ Icc 0 d,
      evolve d (mid d) k (d - x) = -evolve d (mid d) k x := by
    induction k with
    | zero =>
      intro x _
      simp only [evolve, mid]
      ring
    | succ k ih => exact smooth_odd hd (evolve_c d (mid_c d) k) ih
  have hb : ∀ x ∈ Icc (d / 2) d, 0 ≤ evolve d (mid d) n x ∧
      evolve d (mid d) n x ≤ (2 * oddRate d) ^ n / d * cubic d x := by
    induction n with
    | zero =>
      intro x hx
      refine ⟨sub_nonneg.mpr hx.1, ?_⟩
      rw [evolve, pow_zero, one_div, inv_mul_eq_div, le_div_iff₀ hp]
      exact (cubic_bounds hd hx).1
    | succ n ih =>
      have hf := evolve_c d (mid_c d) n
      let a := (2 * oddRate d) ^ n / d
      have ha : 0 ≤ a := div_nonneg (pow_nonneg hr n) hp.le
      have hc : Continuous (fun y ↦ a * cubic d y) := continuous_const.mul (cubic_c d)
      have ht : ∀ y ∈ Icc 0 d, a * cubic d (d - y) - evolve d (mid d) n (d - y) =
          -(a * cubic d y - evolve d (mid d) n y) := by
        intro y hy
        rw [ho n y hy]
        unfold cubic mid
        ring
      intro x hx
      refine ⟨smooth_half hd hf (ho n) (fun y hy ↦ (ih y hy).1) x hx, ?_⟩
      have hh := smooth_half hd (hc.sub hf) ht
        (fun y hy ↦ sub_nonneg.mpr (ih y hy).2) x hx
      unfold smooth at hh
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hh
      calc
        _ ≤ a * smooth d (cubic d) x := sub_nonneg.mp hh
        _ ≤ a * (2 * oddRate d * cubic d x) :=
          mul_le_mul_of_nonneg_left (cubic_test hd hx) ha
        _ = _ := by rw [pow_succ]; unfold a; ring
  have hhalf : ∀ x ∈ Icc (d / 2) d,
      |evolve d (mid d) n x| ≤ (2 * oddRate d) ^ n * d ^ 2 := by
    intro x hx
    rw [abs_of_nonneg (hb x hx).1]
    apply (hb x hx).2.trans
    calc
      _ ≤ (2 * oddRate d) ^ n / d * (d * d ^ 2) :=
        mul_le_mul_of_nonneg_left (cubic_bounds hd hx).2 (div_nonneg (pow_nonneg hr n) hp.le)
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
  intro x hx
  rcases le_total (d / 2) x with h | h
  · exact hhalf x ⟨h, hx.2⟩
  · rw [← abs_neg, ← ho n x hx]
    exact hhalf (d - x) ⟨by linarith, by linarith [hx.1]⟩

#print axioms odd_iterate

end
end Slit
