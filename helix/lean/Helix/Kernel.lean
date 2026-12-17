import Helix.Fourier
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]

/-- Complete the columns by an imaginary constant column to obtain a real relation. -/
private theorem phase_relation (hp7 : 7 ≤ p) (S : Finset (ZMod p))
    (hc : S.card = (p - 1) / 2) (hf : Flat S) :
    ∃ x : ZMod p → ℝ, (∃ i, i ≠ 0 ∧ x i ≠ 0) ∧ (∑ i ∈ univ.erase 0, x i) = 0 ∧
      ∀ j : S, ∑ i ∈ univ.erase 0,
        (x i : ℂ) * (conj (W S i) * ZMod.stdAddChar (i * j.val)) = 0 := by
  let g (i : ZMod p) (j : S) : ℂ :=
    if i = 0 then Complex.I else conj (W S i) * ZMod.stdAddChar (i * j.val)
  have hdep : ¬LinearIndependent ℝ g := by
    intro H
    have hd := H.fintype_card_le_finrank
    rw [ZMod.card, Module.finrank_pi_fintype] at hd
    simp only [Complex.finrank_real_complex, sum_const, card_univ, Fintype.card_coe,
      smul_eq_mul] at hd
    omega
  obtain ⟨x, hx, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hg (j : S) :
      (∑ k ∈ univ.erase 0, (x k : ℂ) * (conj (W S k) *
        ZMod.stdAddChar (k * j.val))) + x 0 * Complex.I = 0 := by
    have e := congrFun hx j
    rw [sum_apply, ← sum_erase_add _ _ (mem_univ 0)] at e
    simp only [Pi.smul_apply, Complex.real_smul, Pi.zero_apply] at e
    convert e using 2
    · exact sum_congr rfl fun k hk ↦ by simp [g, (mem_erase.mp hk).1]
    · simp [g]
  have E : ((∑ k ∈ univ.erase 0, x k : ℝ) : ℂ) * h p +
      (S.card : ℂ) * (x 0 * Complex.I) = 0 := by
    have e := sum_eq_zero (s := (univ : Finset S)) fun j _ ↦ hg j
    rw [sum_add_distrib, sum_comm, sum_const, card_univ, Fintype.card_coe,
      nsmul_eq_mul] at e
    rw [Complex.ofReal_sum, sum_mul]
    refine Eq.trans (congrArg (· + _) (sum_congr rfl ?_)) e
    intro k hk
    have hw : (∑ j : S, ZMod.stdAddChar (k * j.val)) = W S k :=
      S.sum_attach (fun j ↦ ZMod.stdAddChar (k * j))
    rw [← mul_sum, ← mul_sum, hw, mul_comm (conj _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hf k (mem_erase.mp hk).1]
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast (show S.card ≠ 0 by omega)
  have hz : x 0 = 0 := by
    have e := congrArg Complex.im E
    simp [hcard] at e
    exact e
  have hh : h p ≠ 0 := by unfold h; positivity
  refine ⟨x, ⟨i, fun h0 ↦ hi (h0 ▸ hz), hi⟩, ?_, fun j ↦ ?_⟩
  · have e := congrArg Complex.re E
    simpa [hz, hh] using e
  · simpa [hz] using hg j

/-- The signed off-diagonal quadratic form has a nontrivial zero for flat sets. -/
theorem kernel (hp7 : 7 ≤ p) (S : Finset (ZMod p)) (hc : S.card = (p - 1) / 2)
    (hf : Flat S) :
    ∃ x : ZMod p → ℝ, (∃ i, i ≠ 0 ∧ x i ≠ 0) ∧
      ∑ k ∈ univ.erase (0 : ZMod p), ∑ l ∈ (univ.erase (0 : ZMod p)).erase k,
        (T S k l + h p / 2) * (x k + x l) ^ 2 = 0 := by
  obtain ⟨x, hx, hs, hg⟩ := phase_relation hp7 S hc hf
  refine ⟨x, hx, ?_⟩
  let N := univ.erase (0 : ZMod p)
  let C (k l : ZMod p) := T S k l + h p / 2
  have symmC (k l : ZMod p) : C k l = C l k := by
    have he : W S (k - l) = conj (W S (l - k)) := by
      rw [← W_neg, neg_sub]
    unfold C T
    rw [he, ← Complex.conj_re (W S k * _ * _), map_mul, map_mul, starRingEnd_self_apply]
    congr 2
    ring
  have hnull (k : ZMod p) : ∑ l ∈ N, C k l * x l = 0 := by
    have ex : ∑ l ∈ N, W S k * W S (l - k) * conj (W S l) * (x l : ℂ) = 0 := by
      calc
        _ = ∑ j : S, W S k * ZMod.stdAddChar (-(k * j.val)) *
            ∑ l ∈ N, (x l : ℂ) * (conj (W S l) * ZMod.stdAddChar (l * j.val)) := by
          simp only [mul_sum]
          rw [sum_comm (s := univ) (t := N)]
          refine sum_congr rfl fun l _ ↦ ?_
          have ew : W S (l - k) = ∑ j : S, ZMod.stdAddChar ((l - k) * j.val) :=
            (S.sum_attach (fun j ↦ ZMod.stdAddChar ((l - k) * j))).symm
          rw [ew, mul_sum, sum_mul, sum_mul]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
          ring
        _ = 0 := by simp only [N, hg, mul_zero, sum_const_zero]
    have hr := congrArg Complex.re ex
    rw [Complex.re_sum] at hr
    have ht : ∑ l ∈ N, T S k l * x l = 0 := by
      simpa [T, Complex.mul_re] using hr
    simp only [C, add_mul, sum_add_distrib, ht, ← mul_sum, N, hs, mul_zero, add_zero]
  have hrow (k : ZMod p) (hk : k ∈ N) : ∑ l ∈ N, C k l = 2 * C k k := by
    have hkk := hf k (mem_erase.mp hk).1
    have hd : T S k k = (S.card : ℝ) * h p := by
      rw [T, sub_self, W_zero, mul_comm (W S k), mul_assoc, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hkk]
      simp
    have he : (∑ l ∈ N, W S k * W S (l - k) * conj (W S l)) =
        ((p : ℂ) - S.card) * h p := by
      have e : (∑ l, W S k * W S (l - k) * conj (W S l)) =
          W S k * ∑ l, conj (W S l) * W S (l + -k) := by
        rw [mul_sum]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [sub_eq_add_neg]
        ring
      unfold N
      rw [sum_erase_eq_sub (mem_univ _), e, corr, W_neg, zero_sub, W_neg, W_zero,
        map_natCast, ← hkk, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      ring
    have ht : ∑ l ∈ N, T S k l = ((p : ℝ) - S.card) * h p := by
      unfold T
      rw [← Complex.re_sum, he]
      simp
    have hn : (N.card : ℝ) = p - 1 := by
      unfold N
      rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, Nat.cast_sub (by omega),
        Nat.cast_one]
    unfold C
    rw [sum_add_distrib, ht, hd, sum_const, nsmul_eq_mul, hn, size hp7 hc, m]
    ring
  let F (k l : ZMod p) := C k l * (x k + x l) * x k
  have hsum : ∑ k ∈ N, ∑ l ∈ N.erase k, F k l = 0 := by
    refine sum_eq_zero fun k hk ↦ ?_
    unfold F
    rw [← sum_mul, sum_erase_eq_sub hk]
    simp only [mul_add, sum_add_distrib, ← sum_mul, hnull, hrow k hk]
    ring
  have hsum' : ∑ k ∈ N, ∑ l ∈ N.erase k, F l k = 0 := by
    rw [← hsum]
    apply sum_comm'
    intro k l
    simp only [mem_erase]
    exact ⟨fun ⟨a, b, c⟩ ↦ ⟨⟨Ne.symm b, a⟩, c⟩, fun ⟨⟨b, a⟩, c⟩ ↦ ⟨a, Ne.symm b, c⟩⟩
  have e (k l : ZMod p) : C k l * (x k + x l) ^ 2 = F k l + F l k := by
    unfold F
    rw [symmC l k]
    ring
  change ∑ k ∈ N, ∑ l ∈ N.erase k, C k l * (x k + x l) ^ 2 = 0
  simp only [e, sum_add_distrib, hsum, hsum', add_zero]

end Helix
