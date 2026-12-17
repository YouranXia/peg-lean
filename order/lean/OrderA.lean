import OrderA.Ranking
import OrderA.Radius
namespace OrderA

/-- The two largest radii, both equality classes, and the exact trace gap. -/
theorem theorem_A (r s : ℕ) (w : Word) (hr : 2 ≤ r) (hs : 1 ≤ s) (hw : Counts r s w) :
    Counts r s (champ r s) ∧ Counts r s (nextW r s) ∧
    rho (nextW r s) < rho (champ r s) ∧
    rho w ≤ rho (champ r s) ∧
    (rho w = rho (champ r s) ↔ Brace w (champ r s)) ∧
    (¬ Brace w (champ r s) → rho w ≤ rho (nextW r s)) ∧
    (rho w = rho (nextW r s) ↔ Brace w (nextW r s)) ∧
    Z (champ r s) - Z (nextW r s) =
      (5 * (2:ℝ)^s - 8 * (-1:ℝ)^s) / 6 * U (r-1) := by
  have h1 := champ_counts r s
  have h2 := next_counts r s hr hs
  have hg := gap r s hr hs
  have hlt := compare_rho r s _ _ h2 h1 (sub_pos.mp hg.1)
  have first : Brace w (champ r s) → rho w = rho (champ r s) :=
    fun h ↦ equal_radius hw h1 (brace_Z h)
  have second : Brace w (nextW r s) → rho w = rho (nextW r s) :=
    fun h ↦ equal_radius hw h2 (brace_Z h)
  refine ⟨h1,h2,hlt,?_,⟨?_,first⟩,?_,⟨?_,second⟩,hg.2⟩
  · rcases classify r s w hr hs hw with h|h|h
    · exact (first h).le
    · exact (second h).le.trans hlt.le
    · exact (h.trans hlt).le
  · intro he
    rcases classify r s w hr hs hw with h|h|h
    · exact h
    · exact (hlt.ne ((second h).symm.trans he)).elim
    · exact ((h.trans hlt).ne he).elim
  · intro hne
    rcases (classify r s w hr hs hw).resolve_left hne with h|h
    · exact (second h).le
    · exact h.le
  · intro he
    rcases classify r s w hr hs hw with h|h|h
    · exact (hlt.ne (he.symm.trans (first h))).elim
    · exact h
    · exact (h.ne he).elim
end OrderA
