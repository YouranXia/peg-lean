import Helix.Centered
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]

/-- Conjugate-linear in the first argument, restricted to the sampled coordinates. -/
def dot (S : Finset (ZMod p)) (u v : ZMod p → ℂ) : ℂ :=
  ∑ j ∈ S, conj (u j) * v j

/-- Total squared perturbation, before averaging. -/
def power (S : Finset (ZMod p)) (v : ZMod p → ℂ) : ℝ :=
  ∑ j ∈ S, ‖v j‖ ^ 2

/-- Signal with independently chosen complex intercept and gain. -/
def signal (k : ZMod p) (c a : ℂ) : ZMod p → ℂ :=
  fun j ↦ c + a * ZMod.stdAddChar (k*j)

/-- A rival fit at l is at least as good as every fit at k. -/
def favors (S : Finset (ZMod p)) (k l : ZMod p) (y : ZMod p → ℂ) : Prop :=
  ∃ c a : ℂ, ∀ e b : ℂ, power S (y - signal l c a) ≤ power S (y - signal k e b)

/-- Length of the projection onto a centered complex line. -/
def score (S : Finset (ZMod p)) (k : ZMod p) (y : ZMod p → ℂ) : ℝ :=
  ‖dot S (col S k) y‖ / Real.sqrt (lengthSq S k)

/-- All attainable mean squared errors that allow an incorrect label or a tie. -/
def errors (S : Finset (ZMod p)) : Set ℝ :=
  {v | ∃ (k l : ZMod p) (c a : ℂ) (y : ZMod p → ℂ),
    k ≠ 0 ∧ l ≠ 0 ∧ k ≠ l ∧ ‖a‖ = 1 ∧ favors S k l y ∧
    power S (y - signal k c a) / (S.card:ℝ) = v}

end Helix
