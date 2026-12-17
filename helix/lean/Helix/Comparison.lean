import Helix.PaleyCost
import Helix.Average
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]

theorem paley_value (hp7 : 7 ≤ p) (hp4 : p % 4 = 3) :
    radiusSq (Q p) * (2 * m p ^ 2) = bound p := by
  obtain ⟨hc,hf,_,_⟩ := paley hp7 hp4
  obtain ⟨hall,k,l,hk,hl,hne,he⟩ := paley_triples hp7 hp4
  have hs : 0 < (Q p).card := by omega
  have hp : (7:ℝ) ≤ p := by exact_mod_cast hp7
  have hm : 0 < m p := by unfold m; linarith
  have ht : 0 ≤ h p * Real.sqrt p := by unfold h; positivity
  apply le_antisymm
  · have e := sample_min (Q p) hs k l hk hl hne
    rw [size hp7 hc, flat_cost hp7 hc hf hk hl hne] at e
    have hh := flat_norm hp7 hc hf hk hl hne
    rw [he, neg_add_cancel, mul_zero] at hh
    have hn : ‖gram (Q p) k l‖ = h p * Real.sqrt p :=
      (sq_eq_sq₀ (norm_nonneg _) ht).mp (sub_eq_zero.mp hh)
    rwa [hn] at e
  · rw [← size hp7 hc]
    apply sample_bound _ hs k l hk hl hne
    intro i j hi hj hij
    have hh := flat_norm hp7 hc hf hi hj hij
    have hv : 0 ≤ T (Q p) i j + h p / 2 := by linarith only [hall i j hi hj hij]
    have hn : ‖gram (Q p) i j‖ ≤ h p * Real.sqrt p := by
      apply le_of_sq_le_sq _ ht
      exact sub_nonpos.mp (hh.trans_le
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hv))
    rw [flat_cost hp7 hc hf hi hj hij]
    unfold bound
    linarith

theorem explicit_value (hp7 : 7 ≤ p) (hp4 : p % 4 = 3) :
    radiusSq (Q p) = ((p : ℝ) * (p - 3 : ℝ) - (p + 1 : ℝ) * Real.sqrt p) /
      (2 * ((p : ℝ) - 1) ^ 2) := by
  have e := paley_value hp7 hp4
  have hp : (7:ℝ) ≤ p := by exact_mod_cast hp7
  have hn : (p:ℝ) - 1 ≠ 0 := by linarith
  apply (eq_div_iff (by positivity)).mpr
  unfold bound h m at e
  linear_combination 4*e

theorem pair_bound (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    {S : Finset (ZMod p)} (hc : S.card = (p-1)/2)
    (hle : radiusSq (Q p) ≤ radiusSq S) :
    ∀ k l : ZMod p, k ≠ 0 → l ≠ 0 → k ≠ l → bound p ≤ cost S k l := by
  intro k l hk hl hne
  rw [← paley_value hp7 hp4, ← size hp7 hc]
  exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans
    (sample_min S (by omega) k l hk hl hne)

theorem triple_bound (hp7 : 7 ≤ p) {S : Finset (ZMod p)}
    (hc : S.card = (p-1)/2) (hf : Flat S)
    (hb : ∀ k l : ZMod p, k ≠ 0 → l ≠ 0 → k ≠ l → bound p ≤ cost S k l) :
    ∀ k l, k ≠ 0 → l ≠ 0 → k ≠ l → 0 ≤ T S k l + h p / 2 := by
  intro k l hk hl hne
  have he := hb k l hk hl hne
  rw [flat_cost hp7 hc hf hk hl hne, bound] at he
  have hn : ‖gram S k l‖ ≤ h p * Real.sqrt p := by linarith
  have hh := sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  rw [flat_norm hp7 hc hf hk hl hne] at hh
  have hp : (7:ℝ) ≤ p := by exact_mod_cast hp7
  have hm : -2 * m p < 0 := by unfold m; linarith
  exact le_of_not_gt fun hneg ↦ (mul_pos_of_neg_of_neg hm hneg).not_ge hh

end Helix
