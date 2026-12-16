import Result

open Filter Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- The full optimum statement for the model in physical length units. -/
def SlitConclusion (F : ℝ → ℕ → ℝ → ℝ) : Prop :=
  let M := fun (b : ℝ) (n : ℕ) ↦
    {D : ℝ | 0 < D ∧ ∀ X : ℝ, 0 < X → F b n D ≤ F b n X}
  (∀ b : ℝ, 0 < b → ∀ n : ℕ, 2 ≤ n → (M b n).Nonempty ∧ IsCompact (M b n)) ∧
  ∃ P : ℝ, 0 < P ∧ ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, 0 < b → ∀ D ∈ M b n,
    |D / (b*root4 n) - κ| ≤ P / Real.sqrt (root4 n) ∧
    |F b n D - b^2*(2*(n:ℝ)/3 + 2*Real.sqrt (A*B)*Real.sqrt (n:ℝ))|
      ≤ b^2*(P * root4 n)

end
end Slit
