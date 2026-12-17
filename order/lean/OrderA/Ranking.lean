import OrderA.Witness
import OrderA.Two
import OrderA.Exclusion
import OrderA.Decompose

namespace OrderA

/-- A cyclic word belongs to one of the two stated classes or is strictly worse. -/
theorem classify (r s : ℕ) (w : Word) (hr : 2 ≤ r) (hs : 1 ≤ s) (hw : Counts r s w) :
    Brace w (champ r s) ∨ Brace w (nextW r s) ∨ rho w < rho (nextW r s) := by
  obtain ⟨x,xs,hrot,chain⟩ := decompose r s w hr hs hw
  have hc := rot_counts hrot hw
  have he := equal_radius hw hc (rot_Z hrot)
  cases xs with
  | nil =>
    left
    apply rot_brace hrot
    simp only [flat,List.flatMap_cons,List.flatMap_nil,List.append_nil] at hc ⊢
    exact one_shape r s x hc
  | cons y ys =>
    right
    cases ys with
    | nil =>
      simp only [ChainTo] at chain
      obtain ⟨hlt,heq⟩ := two_blocks x y r s hr hs hc chain.1 chain.2
      rcases hlt.eq_or_lt with h|h
      · exact Or.inl (rot_brace hrot (heq h.ge))
      · right
        rw [he]
        apply compare_rho r s _ _ hc (next_counts r s hr hs)
        rwa [Z_next r s hr hs]
    | cons z zs =>
      right
      rw [he]
      exact under_loses r s hr hs _ hc (many_blocks x y z zs r s hs hc chain)
end OrderA
