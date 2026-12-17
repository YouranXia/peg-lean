import OrderA.Balance
import OrderA.Pad
namespace OrderA
open Letter Kind

/-- A balanced triple has a change of letter across a gap opposite an even core. -/
private theorem conflict_rotation (x y z : Block) (h : Balanced x y z) :
    (x.last ≠ y.first ∧ (z.k = ea ∨ z.k = ec)) ∨
    (y.last ≠ z.first ∧ (x.k = ea ∨ x.k = ec)) ∨
    (z.last ≠ x.first ∧ (y.k = ea ∨ y.k = ec)) := by
  revert h
  unfold Balanced Block.last Block.first
  cases x.k <;> cases y.k <;> cases z.k <;> decide

/-- Combine the changing edge with the padded even core across the other two gaps. -/
private theorem conflict_bound (x y z : Block) (hx : x.g = 1) (hy : y.g = 1) (hz : z.g = 1)
    (hm : x.last ≠ y.first ∧ (z.k = ea ∨ z.k = ec)) :
    Under (flat [x, y, z]) 0.814 := by
  have he : Cap x.last y.first [x.last, b] 0.903 := by
    have hl := last_ne x
    have hf := start_ne y
    have hn := hm.1
    generalize x.last = i at hl hn ⊢
    generalize y.first = j at hf hn ⊢
    cases i <;> cases j <;> first | contradiction | exact edge_abc | exact edge_cba
  obtain ⟨u, hu, hcu⟩ := core_end x
  obtain ⟨v, hv, hcv⟩ := core_end y
  have hp : Cap b b ([b] ++ z.core) 0.9423 := by
    have hc := pad_basic z
    rcases hm.2 with hk | hk <;> rw [hk] at hc <;> exact hc
  have h := (((hcu.pre he).trans (hcv.pre (to_b _ (last_ne y)))).trans hp).trans
    (from_b _ (start_ne x))
  have hw := under_self (d := 0.814) h (by norm_num) (by norm_num)
  simpa [flat, Block.word, hu, hv, hx, hy, hz, run, List.append_assoc] using hw

/-- Three balanced blocks with unit gaps have a closed bound below 0.814. -/
theorem three_one (x y z : Block) (hb : Balanced x y z)
    (hx : x.g = 1) (hy : y.g = 1) (hz : z.g = 1) :
    Under (flat [x,y,z]) 0.814 := by
  rcases conflict_rotation x y z hb with h | h | h
  · exact conflict_bound x y z hx hy hz h
  · exact Under.rot (rot3 x y z) (conflict_bound y z x hy hz hx h)
  · exact Under.rot (rot3 z x y).symm (conflict_bound z x y hz hx hy h)
end OrderA
