import OrderA.Balance
import OrderA.Pad
namespace OrderA
open Letter Kind

set_option maxHeartbeats 2500000 in
/-- The spin condition bounds the three costs with either one or two extra letters. -/
private theorem extra_cost (i j k : Kind) (h : spin i + spin j + spin k = 0) (t : Bool) :
    0 ≤ cost i true * cost j t * cost k false ∧
    cost i true * cost j t * cost k false < (if t then 0.831 else 0.848) := by
  cases i <;> cases j <;> cases k <;> norm_num [spin] at h <;>
    cases t <;> norm_num [cost]

/-- Assign one extra letter to the first core and, if possible, one to the second. -/
private theorem extra_first (x y z : Block) (hb : Balanced x y z)
    (hx : 2 ≤ x.g) (hy : 1 ≤ y.g) (hz : 1 ≤ z.g)
    (hu : x.g + y.g + z.g = 4 ∨ 3 ≤ x.g ∨ 2 ≤ y.g) :
    Under (flat [x,y,z]) (if x.g + y.g + z.g = 4 then 0.848 else 0.831) := by
  let t := if x.g + y.g + z.g = 4 then false else true
  have splitX (n : ℕ) (hn : n + 1 ≤ x.g) :
      run x.g = b :: (run (x.g - (n+1)) ++ run n) := by
    rw [← run_add, ← run_succ, show x.g - (n+1) + n + 1 = x.g by omega]
  have hc : Cap b b ([b] ++ x.core ++ run x.g ++ y.core ++ run (y.g-1))
      (cost x.k true * cost y.k t) := by
    by_cases h4 : x.g + y.g + z.g = 4
    · have ex : run x.g = b :: (run (x.g-2) ++ [b]) := splitX 1 hx
      simp only [t, if_pos h4, ex, List.append_assoc, List.cons_append, List.nil_append]
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        (((pad_right x).post (cap_run (x.g-2))).trans (pad_basic y)).post (cap_run (y.g-1))
    rcases hu.resolve_left h4 with h3 | h2
    · have ex : run x.g = b :: (run (x.g-3) ++ [b,b]) := splitX 2 h3
      simp only [t, if_neg h4, ex, List.append_assoc, List.cons_append, List.nil_append]
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        (((pad_right x).post (cap_run (x.g-3))).trans (pad_left y)).post (cap_run (y.g-1))
    · have ex : run x.g = b :: (run (x.g-2) ++ [b]) := splitX 1 hx
      have ey : run (y.g-1) = b :: run (y.g-2) := by
        rw [← run_succ, show y.g - 2 + 1 = y.g - 1 by omega]
      simp only [t, if_neg h4, ex, ey, List.append_assoc, List.cons_append, List.nil_append]
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        (((pad_right x).post (cap_run (x.g-2))).trans (pad_right y)).post (cap_run (y.g-2))
  obtain ⟨hn, hl⟩ := extra_cost x.k y.k z.k hb t
  have ht : (if t then (0.831 : ℝ) else 0.848) =
      (if x.g + y.g + z.g = 4 then 0.848 else 0.831) := by
    by_cases h4 : x.g + y.g + z.g = 4 <;> simp [t, h4]
  rw [← ht]
  refine Under.rot ?_ (under_self ((hc.trans (pad_basic z)).post (cap_run (z.g-1))) hn hl)
  have lastB (n : ℕ) (hp : 1 ≤ n) : run n = run (n-1) ++ [b] := by
    simpa only [Nat.sub_add_cancel hp] using run_add (n-1) 1
  simpa only [flat, List.flatMap_cons, List.flatMap_nil, Block.word, List.append_nil,
    lastB y.g hy, lastB z.g hz, List.append_assoc, List.cons_append, List.nil_append] using
    List.isRotated_append (l := x.core ++ run x.g ++ y.core ++ run (y.g-1) ++ [b] ++
      z.core ++ run (z.g-1)) (l' := [b])

/-- Positive gaps with a surplus give a strict bound by rotating to a suitable first gap. -/
theorem three_extra (x y z : Block) (hb : Balanced x y z)
    (hx : 1 ≤ x.g) (hy : 1 ≤ y.g) (hz : 1 ≤ z.g) (h : 4 ≤ x.g + y.g + z.g) :
    Under (flat [x,y,z]) (if x.g + y.g + z.g = 4 then 0.848 else 0.831) := by
  by_cases ux : 2 ≤ x.g ∧ (x.g + y.g + z.g = 4 ∨ 3 ≤ x.g ∨ 2 ≤ y.g)
  · exact extra_first x y z hb ux.1 hy hz ux.2
  by_cases uy : 2 ≤ y.g ∧ (y.g + z.g + x.g = 4 ∨ 3 ≤ y.g ∨ 2 ≤ z.g)
  · rw [show x.g + y.g + z.g = y.g + z.g + x.g by omega]
    exact Under.rot (rot3 x y z) (extra_first y z x hb.rot uy.1 hz hx uy.2)
  rw [show x.g + y.g + z.g = z.g + x.g + y.g by omega]
  exact Under.rot ((rot3 x y z).trans (rot3 y z x))
    (extra_first z x y hb.rot.rot (by omega) hx hy (by omega))
end OrderA
