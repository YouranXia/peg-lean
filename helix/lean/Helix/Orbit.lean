import Helix.PaleyCost
import Helix.Galois
import Helix.Kernel
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]

theorem square_odd (hp4 : p % 4 = 3) {r : ZMod p} (hr : r ∈ Q p) :
    Odd (orderOf r) := by
  obtain ⟨hr0,a,he⟩ := (mem_Q r).mp hr
  have ha : a ≠ 0 := by intro hz; simp [he,hz] at hr0
  have ep : r ^ ((p-1)/2) = 1 := by
    rw [he, ← sq, ← pow_mul, show 2 * ((p-1)/2) = p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one ha
  obtain ⟨k,hk⟩ := orderOf_dvd_of_pow_eq_one ep
  by_contra hn
  obtain ⟨s,hs⟩ := Nat.not_odd_iff_even.mp hn
  rw [hs, add_mul] at hk
  omega

theorem edge_identity (S : Finset (ZMod p)) (k l : ZMod p) :
    T S k l + h p / 2 = 0 ↔
    W S k * W S (l-k) * W S (-l) + W S (-k) * W S (-(l-k)) * W S l +
      (((p : ℂ)+1)/4) = 0 := by
  let z := W S k * W S (l-k) * conj (W S l)
  have hj : W S (-k) * W S (-(l-k)) * W S l = conj z := by
    rw [W_neg, W_neg]
    simp [z]
  rw [hj, W_neg]
  change z.re + h p / 2 = 0 ↔ z + conj z + _ = 0
  rw [Complex.add_conj]
  have hc : ((p:ℂ)+1)/4 = (h p : ℂ) := by unfold h; push_cast; rfl
  rw [hc]
  constructor
  · intro he
    have hr : 2 * z.re + h p = 0 := by linarith
    exact_mod_cast hr
  · intro he
    have hr : 2 * z.re + h p = 0 := by exact_mod_cast he
    linarith

theorem zero_edge (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    {S : Finset (ZMod p)} (hc : S.card = (p-1)/2) (hf : Flat S)
    (ht : ∀ k l, k ≠ 0 → l ≠ 0 → k ≠ l → 0 ≤ T S k l + h p / 2)
    {r : ZMod p} (hr : r ∈ Q p) (hne : r - 1 ≠ 0) :
    T S 1 r + h p / 2 = 0 := by
  have hr0 := ((mem_Q _).mp hr).1
  have ho := square_odd hp4 hr
  obtain ⟨x, ⟨i,hi,hxi⟩, hsum⟩ := kernel hp7 S hc hf
  by_contra hn
  have ht' (t : ZMod p) (ht0 : t ≠ 0) : x (r*t) = -x t := by
    have hr' := mul_ne_zero hr0 ht0
    have hne' : t ≠ r*t := by
      intro he
      exact hne (sub_eq_zero.mpr (mul_right_cancel₀ ht0 (he.symm.trans (one_mul t).symm)))
    have hd : T S t (r*t) + h p / 2 ≠ 0 := by
      intro he
      obtain ⟨σ,hσ⟩ := galois_W t ht0
      apply hn
      apply (edge_identity S 1 r).mpr
      apply σ.injective
      simp only [map_add, map_div₀, map_mul, map_natCast, map_ofNat, map_one,
        map_zero, hσ, sub_mul, neg_mul, one_mul]
      exact (edge_identity S t (r*t)).mp he
    have nonneg (k : ZMod p) (hk : k ∈ univ.erase (0:ZMod p))
        (l : ZMod p) (hl : l ∈ (univ.erase (0:ZMod p)).erase k) :
        0 ≤ (T S k l + h p / 2) * (x k + x l) ^ 2 := by
      exact mul_nonneg (ht k l (mem_erase.mp hk).1
        (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1.symm) (sq_nonneg _)
    have et := (sum_eq_zero_iff_of_nonneg
      (fun k hk ↦ sum_nonneg (nonneg k hk))).mp hsum t (by simp [ht0])
    have el := (sum_eq_zero_iff_of_nonneg
      (nonneg t (by simp [ht0]))).mp et (r*t) (by simp [hr',hne'.symm])
    have hz := sq_eq_zero_iff.mp ((mul_eq_zero.mp el).resolve_left hd)
    linarith
  have hpow (n : ℕ) : x (r^n*i) = (-1)^n * x i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ht' _ (mul_ne_zero (pow_ne_zero _ hr0) hi), ih,
        pow_succ']
      ring
  have he := hpow (orderOf r)
  rw [pow_orderOf_eq_one, one_mul, ho.neg_one_pow] at he
  exact hxi (by linarith)

end Helix
