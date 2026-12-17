import OrderA.Edges
namespace OrderA
open Letter Kind

theorem Cap.pre {i j k : Letter} {w z : Word} {d : ℝ}
    (h : Cap i j w 1) (g : Cap j k z d) : Cap i k (w ++ z) d := by
  simpa only [one_mul] using h.trans g

theorem Cap.post {i j k : Letter} {w z : Word} {d : ℝ}
    (h : Cap i j w d) (g : Cap j k z 1) : Cap i k (w ++ z) d := by
  simpa only [mul_one] using h.trans g

theorem cap_ac (n : ℕ) : Cap a a (ac n) 1 := by
  induction n with
  | zero => exact cap_nil _
  | succ n ih => rw [ac_succ]; exact edge_ac.pre (edge_ca.pre ih)
theorem cap_ca (n : ℕ) : Cap c c (ca n) 1 := by
  induction n with
  | zero => exact cap_nil _
  | succ n ih => rw [ca_succ]; exact edge_ca.pre (edge_ac.pre ih)
theorem cap_run (n : ℕ) : Cap b b (run n) 1 := by
  induction n with
  | zero => exact cap_nil _
  | succ n ih => rw [run_succ]; exact edge_bb.pre ih

theorem start_ne (x : Block) : x.first ≠ b := by
  cases x with | mk k n g => cases k <;> simp [Block.first]
theorem last_ne (x : Block) : x.last ≠ b := by
  cases x with | mk k n g => cases k <;> simp [Block.last]

theorem core_end (x : Block) : ∃ w, x.core = w ++ [x.last] ∧ Cap x.first x.last w 1 := by
  rcases x with ⟨k,n,g⟩
  cases k
  · exact ⟨ac n ++ [a], by simp only [Block.core, Block.last,ac_end,List.append_assoc,
      List.cons_append,List.nil_append], (cap_ac n).pre edge_ac⟩
  · exact ⟨ca n ++ [c], by simp only [Block.core, Block.last,ca_end,List.append_assoc,
      List.cons_append,List.nil_append], (cap_ca n).pre edge_ca⟩
  · exact ⟨ac n, rfl,cap_ac n⟩
  · exact ⟨ca n, rfl,cap_ca n⟩

theorem from_b (i : Letter) (h : i ≠ b) : Cap b i [b] 0.9759 := by
  cases i
  · exact edge_ba
  · contradiction
  · exact edge_bc
theorem to_b (i : Letter) (h : i ≠ b) : Cap i b [i] 0.9759 := by
  cases i
  · exact edge_ab
  · contradiction
  · exact edge_cb
end OrderA
