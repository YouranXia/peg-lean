import OrderA

open OrderA OrderA.Letter
#check OrderA.theorem_A
#check OrderA.radius_spectrum_isGreatest
#check OrderA.decompose
#check OrderA.gap
#check OrderA.classify
#print axioms OrderA.theorem_A
#print axioms OrderA.radius_spectrum_isGreatest
#print axioms OrderA.radius_isGreatest
#print axioms OrderA.classify
#print axioms OrderA.decompose
#print axioms OrderA.brace_Z
#print axioms OrderA.Z_champ
#print axioms OrderA.Z_next
#print axioms OrderA.gap
#print axioms OrderA.next_lower
#print axioms OrderA.even_opt
#print axioms OrderA.odd_lt
#print axioms OrderA.two_blocks
#print axioms OrderA.many_blocks
#print axioms OrderA.cap_closed
#print axioms OrderA.four_or_more
#print axioms OrderA.triple_contact
#print axioms OrderA.three_one
#print axioms OrderA.three_extra
#print axioms OrderA.under_loses

example : Counts 2 1 [a,a,c,b,c] := by unfold Counts; decide
example : ¬ Counts 2 1 [a,a,c,b,a] := by unfold Counts; decide
example : champ 2 4 = [a,c,a,c,b,b,b,b] := by decide
example : nextW 2 1 = [a,a,c,b,c] := by decide
example : nextW 2 4 = [a,b,b,b,a,c,b,c] := by decide

example : Z (champ 2 4) - Z (nextW 2 4) = 12 := by
  rw [(gap 2 4 (by decide) (by decide)).2]
  norm_num [U]

example : Z (champ 2 1) - Z (nextW 2 1) = 3 := by
  rw [(gap 2 1 (by decide) (by decide)).2]
  norm_num [U]

example : Z (champ 3 6) - Z (nextW 3 6) = 312 := by
  rw [(gap 3 6 (by decide) (by decide)).2]
  norm_num [U]
