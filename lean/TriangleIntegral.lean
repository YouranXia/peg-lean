import Insertions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open MeasureTheory
set_option autoImplicit false
namespace Slit
noncomputable section

/-- The mixed difference of an even function with displacements `u` and `v`. -/
def triDiff (E : ℝ → ℝ) (u v : ℝ) : ℝ :=
  E u + E v - (E (u + v) + E (u - v)) / 2

/-- Along a line of constant total displacement, the difference reduces to one primitive. -/
lemma triangle_slice {E : ℝ → ℝ} (hc : Continuous E) (he : ∀ t, E (-t) = E t) (s : ℝ) :
    (∫ u in (0 : ℝ)..s, triDiff E u (s - u)) =
      3 / 2 * (∫ t in (0 : ℝ)..s, E t) - s / 2 * E s := by
  have href : (∫ t in -s..(0 : ℝ), E t) = ∫ t in (0 : ℝ)..s, E t := by
    simpa only [neg_zero, he] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := s) E).symm
  have hmid : (∫ u in (0 : ℝ)..s, E (2 * u - s)) = ∫ t in (0 : ℝ)..s, E t := by
    rw [intervalIntegral.integral_comp_mul_sub E (by norm_num : (2 : ℝ) ≠ 0) s,
      mul_zero, zero_sub, show 2 * s - s = s by ring, smul_eq_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-s) 0)
        (hc.intervalIntegrable 0 s), href]
    ring
  have hleft : Continuous (fun u ↦ E (s - u)) := by fun_prop
  have hplus : Continuous (fun u ↦ E u + E (s - u)) := hc.add hleft
  have hright : Continuous (fun u ↦ E (2 * u - s)) := by fun_prop
  have hsum : Continuous (fun u ↦ (E s + E (2 * u - s)) / 2) := by fun_prop
  have hexp (u : ℝ) : triDiff E u (s - u) = E u + E (s - u) - (E s + E (2 * u - s)) / 2 := by
    rw [triDiff, show u + (s - u) = s by ring, show u - (s - u) = 2 * u - s by ring]
  simp_rw [hexp]
  rw [intervalIntegral.integral_sub (hplus.intervalIntegrable 0 s)
      (hsum.intervalIntegrable 0 s),
    intervalIntegral.integral_add (hc.intervalIntegrable 0 s) (hleft.intervalIntegrable 0 s),
    intervalIntegral.integral_comp_sub_left E s, sub_self, sub_zero,
    intervalIntegral.integral_div, intervalIntegral.integral_add
      (continuous_const.intervalIntegrable 0 s) (hright.intervalIntegrable 0 s),
    intervalIntegral.integral_const, smul_eq_mul, hmid]
  ring

/-- The triangular average of the mixed difference has a quadratic one-dimensional weight. -/
theorem triangle_integral {E : ℝ → ℝ} (hc : Continuous E) (he : ∀ t, E (-t) = E t) :
    (∫ s in (0 : ℝ)..1, (4 / 5 * s) * ∫ u in (0 : ℝ)..s, triDiff E u (s - u)) =
      ∫ t in (0 : ℝ)..1, (3 / 5 - t ^ 2) * E t := by
  let F := fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, E u
  have hF (s : ℝ) : HasDerivAt F (E s) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun s ↦ (hF s).continuousAt
  have hp (s : ℝ) : HasDerivAt (fun t : ℝ ↦ 3 / 5 * (t ^ 2 - 1)) (6 / 5 * s) s := by
    convert (((hasDerivAt_id' s).pow 2).sub_const 1).const_mul (3 / 5 : ℝ) using 1
    ring
  have hzero : (∫ t in (0 : ℝ)..1, 6 / 5 * t * F t + 3 / 5 * (t ^ 2 - 1) * E t) = 0 := by
    rw [intervalIntegral.integral_deriv_mul_eq_sub
      (u := fun t : ℝ ↦ 3 / 5 * (t ^ 2 - 1)) (u' := fun t : ℝ ↦ 6 / 5 * t)
      (v := F) (v' := E) (fun x _ ↦ hp x) (fun x _ ↦ hF x)
      (by apply Continuous.intervalIntegrable; fun_prop) (hc.intervalIntegrable 0 1)]
    simp [F]
  have hz (a : ℝ) :
      a = a + ∫ t in (0 : ℝ)..1, 6 / 5 * t * F t + 3 / 5 * (t ^ 2 - 1) * E t := by
    rw [hzero, add_zero]
  rw [hz (∫ t in (0 : ℝ)..1, (3 / 5 - t ^ 2) * E t), ← intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only [F]
  rw [triangle_slice hc he s]
  ring

#print axioms triangle_integral
end
end Slit
