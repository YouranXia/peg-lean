import Box
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Pair the two lagged differences across the point `(d - s - t) / 2`. -/
def reflectDiff (d s t : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f x - f (d - s - t - x)) * (g (x + s) - g (x + t))

/-- Reflection exchanges the two translates of a function symmetric about `d / 2`. -/
theorem reflect_integral {d s t : ℝ} {f g : ℝ → ℝ}
    (hi : ∀ a b : ℝ, Integrable (fun x : ℝ ↦ f (x + a) * g (x + b)))
    (ho : ∀ x, g (d - x) = g x) :
    Integrable (reflectDiff d s t f g) ∧
      (∫ x : ℝ, reflectDiff d s t f g x) = 2 * (lag f g s - lag f g t) := by
  let q : ℝ → ℝ := fun x ↦ f x * g (x + s) - f x * g (x + t)
  have hp (u : ℝ) : Integrable (fun x : ℝ ↦ f x * g (x + u)) := by
    simpa only [add_zero] using hi 0 u
  have hq : Integrable q := (hp s).sub' (hp t)
  have he : reflectDiff d s t f g = fun x ↦ q x + q (d - s - t - x) := by
    funext x
    dsimp only [q, reflectDiff]
    rw [show d - s - t - x + s = d - (x + t) by ring,
      show d - s - t - x + t = d - (x + s) by ring, ho, ho]
    ring
  rw [he]
  refine ⟨hq.add'' (hq.comp_sub_left (d - s - t)), ?_⟩
  rw [integral_add hq (hq.comp_sub_left _), integral_sub_left_eq_self q volume,
    ← two_mul]
  exact congrArg (2 * ·) (integral_sub (hp s) (hp t))

/-- On either side of the reflection point the two mass differences have the same sign. -/
lemma reflect_nonneg {d s t : ℝ} (hd : 0 < d) (hs : 0 ≤ s) (hst : s ≤ t)
    (j k : ℕ) (x : ℝ) : 0 ≤ reflectDiff d s t (cutMass j d) (cutMass k d) x := by
  have hsum : 0 ≤ s + t := add_nonneg hs (hs.trans hst)
  have hdif : 0 ≤ t - s := sub_nonneg.mpr hst
  unfold reflectDiff
  rcases le_total (2 * x) (d - s - t) with hx | hx
  · apply mul_nonneg_of_nonpos_of_nonpos
    · apply sub_nonpos.mpr
      apply cutMass_order hd j
      apply sq_le_sq.mp
      nlinarith only [mul_nonneg hsum (sub_nonneg.mpr hx)]
    · apply sub_nonpos.mpr
      apply cutMass_order hd k
      apply sq_le_sq.mp
      nlinarith only [mul_nonneg hdif (sub_nonneg.mpr hx)]
  · apply mul_nonneg
    · apply sub_nonneg.mpr
      apply cutMass_order hd j
      apply sq_le_sq.mp
      nlinarith only [mul_nonneg hsum (sub_nonneg.mpr hx)]
    · apply sub_nonneg.mpr
      apply cutMass_order hd k
      apply sq_le_sq.mp
      nlinarith only [mul_nonneg hdif (sub_nonneg.mpr hx)]

#print axioms reflect_integral
#print axioms reflect_nonneg

end
end Slit
