import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.List.Rotate
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

noncomputable section
namespace OrderA

inductive Letter | a | b | c deriving DecidableEq, Repr, Inhabited
open Letter
abbrev Word := List Letter
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def q : Letter → ℝ | a => 1 | b => 2 | c => 4
def M (x : Letter) : Mat := !![1, q x; 1, 0]
def P (w : Word) : Mat := (w.map M).prod
def Z (w : Word) : ℝ := (P w).trace
def rad (T : Mat) : ℝ :=
  (T.trace + Real.sqrt (T.trace ^ 2 - 4 * T.det)) / 2
def rho (w : Word) : ℝ := rad (P w)

def Counts (r s : ℕ) (w : Word) : Prop :=
  w.count a = r ∧ w.count b = s ∧ w.count c = r

def Brace (w v : Word) : Prop :=
  List.IsRotated w v ∨ List.IsRotated w v.reverse

def run (s : ℕ) : Word := List.replicate s b
def ac (r : ℕ) : Word := List.flatten (List.replicate r [a,c])
def ca (r : ℕ) : Word := List.flatten (List.replicate r [c,a])
def champ (r s : ℕ) : Word := ac r ++ run s
def nextW (r s : ℕ) : Word := [a] ++ run (s-1) ++ ac (r-1) ++ [b,c]
def U : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => 6 * U (n + 1) - 4 * U n

def p : ℝ := Real.sqrt 5
def lam : ℝ := 3 + p
def mu : ℝ := 3 - p
def al : ℝ := (7 - 3 * p) / 2
def scale (r s : ℕ) : ℝ := lam ^ r * 2 ^ s
def yy (g : ℕ) : ℝ := -2 * (-1 / 2 : ℝ) ^ g
def uu (s : ℕ) : ℝ := 4 * (-1 / 2 : ℝ) ^ s
def target (r s : ℕ) : ℝ :=
  (29+5*p)/48 + (139-61*p)/48 * al^(r-1) +
  (5-p)/60 * uu s + (5-2*p)/30 * al^(r-1) * uu s
end OrderA
