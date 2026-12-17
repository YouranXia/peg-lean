import Helix.Comparison
import Helix.Gap
import Helix.Seven
import Helix.Threshold
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]

/-- A non-flat sample strictly loses against the Paley design. -/
theorem nonflat_lt (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    {S : Finset (ZMod p)} (hc : S.card = (p-1)/2) (hn : ¬ Flat S) :
    radiusSq S < radiusSq (Q p) := by
  by_contra! hle
  have ha := necessary hp7 hc (pair_bound hp7 hp4 hc hle)
  have hm (t : ZMod p) : ‖W S t‖ ≤ m p := by
    rw [← size hp7 hc]
    exact norm_le_card S t
  by_cases h7 : p = 7
  · subst p
    obtain ⟨t,ht,hx⟩ := seven_gap S (by omega) hn
    have hs := small_gap (hm t) hx
    have he := ha t ht
    norm_num at he
    norm_num at hs
    exact hs.not_ge he
  · obtain ⟨t,ht,hx⟩ := spectral_gap hp7 hp4 S hc hn
    exact (large_gap (by omega : 11 ≤ p) (norm_nonneg _) (hm t) hx).not_ge (ha t ht)

end Helix
