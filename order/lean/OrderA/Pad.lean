import OrderA.Stretch
import OrderA.Arms
import OrderA.Tails
namespace OrderA
open Letter Kind
/-- Uniform bound for a block between two b's, with or without one extra b. -/
noncomputable def cost (k : Kind) (extra : Bool) : ℝ :=
  match k, extra with
  | ea, false | ec, false => 0.9423
  | ea, true | ec, true => 0.9251
  | oa, false | oc, false => 0.9524
  | oa, true => 0.9423
  | oc, true => 0.9334

/-- Bound the path from b through the core back to b. -/
theorem pad_basic (x : Block) : Cap b b ([b] ++ x.core) (cost x.k false) := by
  rcases x with ⟨k, _ | n, g⟩ <;> cases k
  · exact edge_bacb
  · exact edge_bcab
  · exact (edge_ba.trans edge_ab).weaken (by norm_num) (by norm_num [cost])
  · exact (edge_bc.trans edge_cb).weaken (by norm_num) (by norm_num [cost])
  · simp only [Block.core, cost, ac_succ (n+1), ac_end n]
    exact (((edge_bac.post edge_ca).post (cap_ac n)).trans edge_acb).weaken
      (by norm_num) (by norm_num)
  · simp only [Block.core, cost, ca_succ (n+1), ca_end n]
    exact (((edge_bca.post edge_ac).post (cap_ca n)).trans edge_cab).weaken
      (by norm_num) (by norm_num)
  · simp only [Block.core, cost, ac_succ]
    exact (((edge_bac.post edge_ca).post (cap_ac n)).trans edge_ab).weaken
      (by norm_num) (by norm_num)
  · simp only [Block.core, cost, ca_succ]
    exact (((edge_bca.post edge_ac).post (cap_ca n)).trans edge_cb).weaken
      (by norm_num) (by norm_num)

/-- An extra b before the core gives the tighter bound. -/
theorem pad_left (x : Block) : Cap b b ([b,b] ++ x.core) (cost x.k true) := by
  rcases x with ⟨k, _ | n, g⟩ <;> cases k
  · exact edge_bbacb
  · exact edge_bbcab
  · exact edge_bbab
  · exact edge_bbcb
  · simp only [Block.core, cost, ac_succ (n+1), ac_end n]
    exact (((edge_bbac.post edge_ca).post (cap_ac n)).trans edge_acb).weaken
      (by norm_num) (by norm_num)
  · simp only [Block.core, cost, ca_succ (n+1), ca_end n]
    exact (((edge_bbca.post edge_ac).post (cap_ca n)).trans edge_cab).weaken
      (by norm_num) (by norm_num)
  · simp only [Block.core, cost, ac_succ]
    exact (((edge_bbac.post edge_ca).post (cap_ac n)).trans edge_ab).weaken
      (by norm_num) (by norm_num)
  · simp only [Block.core, cost, ca_succ]
    exact (((edge_bbca.post edge_ac).post (cap_ca n)).trans edge_cb).weaken
      (by norm_num) (by norm_num)

/-- An extra b after the core gives the same tighter bound. -/
theorem pad_right (x : Block) : Cap b b ([b] ++ x.core ++ [b]) (cost x.k true) := by
  rcases x with ⟨k, _ | n, g⟩ <;> cases k
  · exact edge_bacbb
  · exact edge_bcabb
  · exact edge_babb
  · exact edge_bcbb
  · simp only [Block.core, cost, ac_succ (n+1), ac_end n,
      List.append_assoc, List.cons_append, List.nil_append]
    exact (((edge_bac.post edge_ca).post (cap_ac n)).trans edge_acbb).weaken
      (by norm_num) (by norm_num)
  · simp only [Block.core, cost, ca_succ (n+1), ca_end n,
      List.append_assoc, List.cons_append, List.nil_append]
    exact (((edge_bca.post edge_ac).post (cap_ca n)).trans edge_cabb).weaken
      (by norm_num) (by norm_num)
  · simp only [Block.core, cost, ac_end,
      List.append_assoc, List.cons_append, List.nil_append]
    exact ((edge_ba.post (cap_ac n)).trans (edge_ac.pre edge_cabb)).weaken
      (by norm_num) (by norm_num)
  · simp only [Block.core, cost, ca_end,
      List.append_assoc, List.cons_append, List.nil_append]
    exact ((edge_bc.post (cap_ca n)).trans (edge_ca.pre edge_acbb)).weaken
      (by norm_num) (by norm_num)
end OrderA
