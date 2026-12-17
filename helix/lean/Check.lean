import Helix

#check Helix.conjecture_C
#check Helix.equality_affine
#check Helix.count_maximizers
#check Helix.signal_design
#check Helix.errors_spec
#print axioms Helix.conjecture_C
#print axioms Helix.equality_affine
#print axioms Helix.count_maximizers
#print axioms Helix.signal_design
#print axioms Helix.errors_spec
#print axioms Helix.centered_formula
#print axioms Helix.favors_iff
#print axioms Helix.pair_distance
#print axioms Helix.kernel
#print axioms Helix.paley
#print axioms Helix.spectral_gap
#print axioms Helix.classify
#print axioms Helix.nonflat_lt
#print axioms Helix.galois_W
#print axioms Helix.torsion
#print axioms Helix.torsion_translate
#print axioms Helix.shape_affine
#print axioms Helix.shape_count

open Helix

example :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    Set.ncard {S : Finset (ZMod 7) | S.card = 3 ∧ radiusSq S = radiusSq (Q 7)} = 14 :=
  count_maximizers 7 (by decide) (by decide) (by decide)

example :
    letI : Fact (Nat.Prime 11) := ⟨by decide⟩
    Set.ncard {S : Finset (ZMod 11) | S.card = 5 ∧ radiusSq S = radiusSq (Q 11)} = 22 :=
  count_maximizers 11 (by decide) (by decide) (by decide)
