import Helix.Strict
import Helix.Invariance
import Helix.Shapes
import Helix.Centered
import Helix.Observations

namespace Helix

/-- Conjecture C and all its equality cases. -/
theorem conjecture_C (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (S : Finset (ZMod p)) (hc : S.card = (p - 1) / 2) :
    letI : Fact p.Prime := ⟨hp⟩
    radiusSq S ≤ radiusSq (Q p) ∧
    radiusSq (Q p) = ((p : ℝ) * (p - 3 : ℝ) - (p + 1 : ℝ) * Real.sqrt p) /
      (2 * ((p : ℝ) - 1) ^ 2) ∧
    (radiusSq S = radiusSq (Q p) ↔ OptimalShape S) := by
  letI : Fact p.Prime := ⟨hp⟩
  have rigidity (hle : radiusSq (Q p) ≤ radiusSq S) : OptimalShape S := by
    have hf : Flat S := by
      by_contra hn
      exact (nonflat_lt hp7 hp4 hc hn).not_ge hle
    exact classify hp7 hp4 hc hf (triple_bound hp7 hc hf (pair_bound hp7 hp4 hc hle))
  refine ⟨?_, explicit_value hp7 hp4, fun he ↦ rigidity he.ge, shape_suffices⟩
  exact le_of_not_gt fun hgt ↦ hgt.ne (shape_suffices (rigidity hgt.le)).symm

/-- Equivalent version with arbitrary nonzero dilations. -/
theorem equality_affine (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (S : Finset (ZMod p)) (hc : S.card = (p - 1) / 2) :
    letI : Fact p.Prime := ⟨hp⟩
    radiusSq S = radiusSq (Q p) ↔
      ∃ d a : ZMod p, a ≠ 0 ∧ S = (Q p).image (fun j ↦ d + a*j) := by
  letI : Fact p.Prime := ⟨hp⟩
  exact (conjecture_C p hp hp7 hp4 S hc).2.2.trans (shape_affine hp7 hp4 S)

/-- Count all maximizers with the original site labels retained. -/
theorem count_maximizers (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hp4 : p % 4 = 3) :
    letI : Fact p.Prime := ⟨hp⟩
    Set.ncard {S : Finset (ZMod p) | S.card = (p-1)/2 ∧
      radiusSq S = radiusSq (Q p)} = 2*p := by
  letI : Fact p.Prime := ⟨hp⟩
  have he : {S : Finset (ZMod p) | S.card = (p-1)/2 ∧
      radiusSq S = radiusSq (Q p)} = {S : Finset (ZMod p) | OptimalShape S} := by
    ext S
    constructor
    · rintro ⟨hc,hh⟩
      exact (conjecture_C p hp hp7 hp4 S hc).2.2.mp hh
    · intro hs
      refine ⟨?_, shape_suffices hs⟩
      obtain ⟨d,a,ha,rfl⟩ := (shape_affine hp7 hp4 S).mp hs
      have hi : Function.Injective (fun j ↦ d+a*j) :=
        (add_right_injective d).comp (mul_right_injective₀ ha)
      rw [Finset.card_image_of_injective _ hi, (paley hp7 hp4).1]
  change Set.ncard _ = 2*p
  rw [he, shape_count hp7 hp4]

/-- Sharp, attained limit for the full least-squares experiment, including all ties. -/
theorem signal_design (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (S : Finset (ZMod p)) (hc : S.card = (p - 1) / 2) :
    letI : Fact p.Prime := ⟨hp⟩
    let b := ((p : ℝ) * (p - 3 : ℝ) - (p + 1 : ℝ) * Real.sqrt p) /
      (2 * ((p : ℝ) - 1) ^ 2)
    IsLeast (errors S) (radiusSq S) ∧ IsLeast (errors (Q p)) b ∧ radiusSq S ≤ b ∧
    (IsLeast (errors S) b ↔
      ∃ d a : ZMod p, a ≠ 0 ∧ S = (Q p).image (fun j ↦ d + a*j)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hS := errors_spec S (by omega)
  have hq := (paley hp7 hp4).1
  have hQ := errors_spec (Q p) (by omega)
  obtain ⟨hu,hv,_⟩ := conjecture_C p hp hp7 hp4 S hc
  dsimp only
  rw [← hv, ← equality_affine p hp hp7 hp4 S hc]
  exact ⟨hS, hQ, hu, fun h ↦ hS.unique h, fun e ↦ e ▸ hS⟩

end Helix
