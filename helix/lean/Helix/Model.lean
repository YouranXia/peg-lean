import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix

/-- Number of sampled sites, as a real scalar. -/
def m (p : ℕ) : ℝ := ((p : ℝ) - 1) / 2

/-- Squared Fourier modulus of a difference set. -/
def h (p : ℕ) : ℝ := ((p : ℝ) + 1) / 4

variable {p : ℕ} [Fact p.Prime]

/-- The nonzero square residues. -/
def Q (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := by
  classical
  exact univ.filter fun j ↦ j ≠ 0 ∧ IsSquare j

/-- Fourier sum of the sampling indicator for the positive standard character. -/
def W (S : Finset (ZMod p)) (k : ZMod p) : ℂ :=
  ∑ j ∈ S, ZMod.stdAddChar (k * j)

/-- Flatness at all nonzero frequencies. -/
def Flat (S : Finset (ZMod p)) : Prop :=
  ∀ k : ZMod p, k ≠ 0 → ‖W S k‖ ^ 2 = h p

/-- Real part of a cyclic product of three Gram entries. -/
def T (S : Finset (ZMod p)) (k l : ZMod p) : ℝ :=
  (W S k * W S (l - k) * conj (W S l)).re

/-- All admissible signed frequency pairs. -/
def pairs (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  univ.filter fun u ↦ u.1 ≠ 0 ∧ u.2 ≠ 0 ∧ u.1 ≠ u.2

/-- The centered Gram matrix multiplied by the sample size. -/
def gram (S : Finset (ZMod p)) (k l : ZMod p) : ℂ :=
  (S.card : ℂ) * W S (l - k) - conj (W S k) * W S l

/-- Diagonal of the scaled, centered Gram matrix. -/
def energy (S : Finset (ZMod p)) (k : ZMod p) : ℝ :=
  (S.card : ℝ) ^ 2 - ‖W S k‖ ^ 2

/-- Twice the squared pairwise radius times the sample size squared. -/
def cost (S : Finset (ZMod p)) (k l : ZMod p) : ℝ :=
  min (energy S k) (energy S l) *
    (1 - ‖gram S k l‖ / Real.sqrt (energy S k * energy S l))

/-- Squared radius, as the finite minimum in equation (1). -/
def radiusSq (S : Finset (ZMod p)) : ℝ :=
  sInf {v : ℝ | ∃ k l : ZMod p, k ≠ 0 ∧ l ≠ 0 ∧ k ≠ l ∧ cost S k l = v} /
    (2 * (S.card : ℝ) ^ 2)

/-- A translate of the squares or of their negatives. -/
def OptimalShape (S : Finset (ZMod p)) : Prop :=
  ∃ d : ZMod p, S = (Q p).image (fun j ↦ d + j) ∨ S = (Q p).image (fun j ↦ d - j)

end Helix
