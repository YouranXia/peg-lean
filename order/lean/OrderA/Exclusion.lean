import OrderA.Irregular
import OrderA.Conflict
import OrderA.Positive
namespace OrderA
open Letter

theorem three_blocks (x y z : Block) (r s : ℕ) (hs : 1 ≤ s)
    (hw : Counts r s (flat [x,y,z])) (hc : ChainTo x x [y,z]) :
    Under (flat [x,y,z]) (hurdle s) := by
  have hb := balanced_of_counts x y z r s hw
  have he := hw.2.1
  simp only [flat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.count_append, count_gap, ← Nat.add_assoc] at he
  simp only [ChainTo] at hc
  by_cases h : x.g = 0 ∨ y.g = 0 ∨ z.g = 0
  · exact triple_contact x y z s hs hb hc.1 hc.2.1 hc.2.2 he h
  by_cases h3 : s = 3
  · rw [h3, show hurdle 3 = 0.814 by norm_num [hurdle]]
    exact three_one x y z hb (by omega) (by omega) (by omega)
  have h4 : 4 ≤ x.g + y.g + z.g := by omega
  have hp := three_extra x y z hb (by omega) (by omega) (by omega) h4
  rw [he] at hp
  simpa only [hurdle, if_neg (show s ≠ 1 by omega), if_neg (show s ≠ 2 by omega),
    if_neg h3, show (848:ℝ)/1000 = 0.848 by norm_num,
    show (831:ℝ)/1000 = 0.831 by norm_num] using hp

theorem many_blocks (x y z : Block) (xs : List Block) (r s : ℕ) (hs : 1 ≤ s)
    (hw : Counts r s (flat (x::y::z::xs))) (hc : ChainTo x x (y::z::xs)) :
    Under (flat (x::y::z::xs)) (hurdle s) := by
  cases xs with
  | nil => exact three_blocks _ _ _ r _ hs hw hc
  | cons v vs =>
    exact four_or_more x (y::z::v::vs) s hs hw.2.1 (by simp) hc
end OrderA
