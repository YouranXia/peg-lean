import Helix.Fit
import Helix.Distance
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]

/-- The infimum formula equals the attained, worst-case least-squares perturbation. -/
theorem errors_spec (S : Finset (ZMod p)) (hc : 3 ≤ S.card) :
    IsLeast (errors S) (radiusSq S) := by
  obtain ⟨⟨⟨k,l,hk,hl,hkl,he⟩,hmin⟩,_⟩ := centered_formula S hc
  constructor
  · obtain ⟨y,hy,hd⟩ := (pair_distance S hc k l hk hl 0 1 norm_one).1
    exact ⟨k,l,0,1,y,hk,hl,hkl,norm_one,(favors_iff S hc k l hk hl y).mpr hy,
      hd.trans he⟩
  · rintro v ⟨i,j,c,a,y,hi,hj,hij,ha,hy,rfl⟩
    have hlb : radiusSq S ≤ columnCost S i j := hmin ⟨i,j,hi,hj,hij,rfl⟩
    exact hlb.trans ((pair_distance S hc i j hi hj c a ha).2
      ⟨y, (favors_iff S hc i j hi hj y).mp hy, rfl⟩)

end Helix
