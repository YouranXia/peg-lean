import Insertions
import Mathlib.MeasureTheory.Group.Integral

open MeasureTheory
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Autocorrelation with respect to Lebesgue measure on the line. -/
def acorr (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, f x * f (x + t)

/-- A common translation of the two factors leaves their integral unchanged. -/
lemma acorr_translate (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x : ℝ, f (x + a) * f (x + b)) = acorr f (b - a) := by
  unfold acorr
  rw [← integral_add_right_eq_self (fun x : ℝ ↦ f x * f (x + (b - a))) a]
  simp only [add_assoc, add_sub_cancel]

/-- Autocorrelation of a real function is even. -/
lemma acorr_even (f : ℝ → ℝ) (t : ℝ) : acorr f (-t) = acorr f t := by
  simpa only [zero_sub, add_zero, mul_comm, acorr] using (acorr_translate f t 0).symm

/-- The symmetrized fourth difference is a quarter of the integral of a square. -/
theorem acorr_four {f : ℝ → ℝ}
    (hi : ∀ a b : ℝ, Integrable (fun x : ℝ ↦ f (x + a) * f (x + b))) (u v : ℝ) :
    0 ≤ acorr f 0 - acorr f u - acorr f v + (acorr f (u + v) + acorr f (u - v)) / 2 := by
  let g : ℝ → ℝ := fun x ↦ f (x + u) - f x
  have hg (a b : ℝ) : Integrable (fun x : ℝ ↦ g (x + a) * g (x + b)) ∧
      (∫ x : ℝ, g (x + a) * g (x + b)) =
        acorr f (b - a) - acorr f (u - (b - a)) -
          (acorr f (u + (b - a)) - acorr f (b - a)) := by
    simp only [g, add_assoc, sub_mul]
    simp only [mul_sub]
    have h₁ := (hi (a + u) (b + u)).sub' (hi (a + u) b)
    have h₂ := (hi a (b + u)).sub' (hi a b)
    refine ⟨h₁.sub' h₂, ?_⟩
    rw [integral_sub h₁ h₂, integral_sub (hi (a + u) (b + u)) (hi (a + u) b),
      integral_sub (hi a (b + u)) (hi a b), acorr_translate, acorr_translate,
      acorr_translate, acorr_translate, add_sub_add_right_eq_sub,
      show b - (a + u) = -(u - (b - a)) by ring, acorr_even,
      show b + u - a = u + (b - a) by ring]
  have hp : 0 ≤ ∫ x : ℝ, g (x + 0) * g (x + 0) - g (x + 0) * g (x + v) -
      (g (x + 0) * g (x + v) - g (x + v) * g (x + v)) := by
    apply integral_nonneg
    intro x
    dsimp only [Pi.zero_apply]
    nlinarith only [sq_nonneg (g (x + 0) - g (x + v))]
  rw [integral_sub ((hg 0 0).1.sub' (hg 0 v).1) ((hg 0 v).1.sub' (hg v v).1),
    integral_sub (hg 0 0).1 (hg 0 v).1, integral_sub (hg 0 v).1 (hg v v).1,
    (hg 0 0).2, (hg 0 v).2, (hg v v).2] at hp
  simp only [sub_self, sub_zero, add_zero] at hp
  linarith only [hp]

#print axioms acorr_translate
#print axioms acorr_even
#print axioms acorr_four
end
end Slit
