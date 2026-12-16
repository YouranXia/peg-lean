import Chain
import Moments

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Extend the admissible path mass by zero outside the slit. -/
def cutMass (n : ℕ) (d : ℝ) : ℝ → ℝ := (Icc 0 d).indicator (mass n d)

/-- The extended mass is nonnegative at every height. -/
lemma cutMass_nn {d : ℝ} (hd : 0 < d) (n : ℕ) (x : ℝ) : 0 ≤ cutMass n d x := by
  by_cases hx : x ∈ Icc 0 d
  · rw [cutMass, indicator_of_mem hx]
    exact (mass_pos n hd hx).le
  · rw [cutMass, indicator_of_notMem hx]

/-- Sliding a unit-radius window to the right of the midpoint loses mass. -/
private lemma window_right {d a b : ℝ} {f : ℝ → ℝ} (hf : Integrable f)
    (ho : ∀ {x y : ℝ}, |x - d / 2| ≤ |y - d / 2| → f y ≤ f x)
    (ha : d / 2 ≤ a) (hab : a ≤ b) :
    (∫ t in b - 1..b + 1, f t) ≤ ∫ t in a - 1..a + 1, f t := by
  have hi : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun _ _ ↦ hf.intervalIntegrable
  rw [← sub_nonneg, intervalIntegral.integral_interval_sub_interval_comm
    (hi _ _) (hi _ _) (hi _ _), sub_nonneg, ← intervalIntegral.integral_comp_sub_right,
    ← intervalIntegral.integral_comp_add_right]
  have hp : IntervalIntegrable (fun t ↦ f (t + 1)) volume a b := by
    simpa only [add_sub_cancel_right] using (hi (a + 1) (b + 1)).comp_add_right 1
  have hm : IntervalIntegrable (fun t ↦ f (t - 1)) volume a b := by
    simpa only [sub_add_cancel] using (hi (a - 1) (b - 1)).comp_sub_right 1
  apply intervalIntegral.integral_mono_on hab hp hm
  intro t ht
  apply ho
  rw [abs_of_nonneg (show 0 ≤ t + 1 - d / 2 by linarith [ht.1]), abs_le]
  constructor <;> linarith [ht.1]

/-- Reflect the window center into the upper half before comparing its mass. -/
private lemma window_reflect {d : ℝ} {f : ℝ → ℝ}
    (ho : ∀ {x y : ℝ}, |x - d / 2| ≤ |y - d / 2| → f y ≤ f x) (x : ℝ) :
    (∫ t in x - 1..x + 1, f t) =
      ∫ t in d / 2 + |x - d / 2| - 1..d / 2 + |x - d / 2| + 1, f t := by
  rcases le_total (d / 2) x with hx | hx
  · rw [abs_of_nonneg (sub_nonneg.mpr hx), add_sub_cancel]
  rw [abs_of_nonpos (sub_nonpos.mpr hx),
    show d / 2 + -(x - d / 2) - 1 = d - (x + 1) by ring,
    show d / 2 + -(x - d / 2) + 1 = d - (x - 1) by ring,
    ← intervalIntegral.integral_comp_sub_left]
  apply intervalIntegral.integral_congr
  intro t _
  have he : |d - t - d / 2| = |t - d / 2| := by
    rw [show d - t - d / 2 = -(t - d / 2) by ring, abs_neg]
  exact le_antisymm (ho he.le) (ho he.ge)

/-- Extended path mass decreases with distance from the slit midpoint. -/
theorem cutMass_order {d : ℝ} (hd : 0 < d) (n : ℕ) {x y : ℝ}
    (hxy : |x - d / 2| ≤ |y - d / 2|) : cutMass n d y ≤ cutMass n d x := by
  induction n generalizing x y with
  | zero =>
    by_cases hy : y ∈ Icc 0 d
    · have hx := abs_le.mp (hxy.trans (show |y - d / 2| ≤ d / 2 from
        abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩))
      have hx' : x ∈ Icc 0 d := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [cutMass, indicator_of_mem hy, indicator_of_mem hx']
      simp only [mass, le_refl]
    · rw [cutMass, indicator_of_notMem hy]
      exact cutMass_nn hd 0 x
  | succ n ih =>
    by_cases hy : y ∈ Icc 0 d
    · have hx := abs_le.mp (hxy.trans (show |y - d / 2| ≤ d / 2 from
        abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩))
      have hx' : x ∈ Icc 0 d := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hf : Integrable (cutMass n d) :=
        (integrable_indicator_iff measurableSet_Icc).mpr (mass_c n d).integrableOn_Icc
      have hw (z : ℝ) (hz : z ∈ Icc 0 d) :
          cutMass (n + 1) d z = ∫ t in z - 1..z + 1, cutMass n d t := by
        rw [cutMass, indicator_of_mem hz, mass, ← allowed_step hd hz,
          intervalIntegral.integral_comp_add_left, ← sub_eq_add_neg]
        rfl
      rw [hw y hy, hw x hx', window_reflect ih y, window_reflect ih x]
      exact window_right hf ih (le_add_of_nonneg_right (abs_nonneg _))
        (add_le_add_right hxy _)
    · rw [cutMass, indicator_of_notMem hy]
      exact cutMass_nn hd (n + 1) x

#print axioms cutMass_nn
#print axioms cutMass_order

end
end Slit
