import Helix.Fourier
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]

theorem sample_min (S : Finset (ZMod p)) (hS : 0 < S.card)
    (k l : ZMod p) (hk : k ≠ 0) (hl : l ≠ 0) (hne : k ≠ l) :
    radiusSq S * (2 * (S.card : ℝ) ^ 2) ≤ cost S k l := by
  unfold radiusSq
  rw [div_mul_cancel₀ _ (by positivity)]
  have hf : Set.Finite {v : ℝ | ∃ k l : ZMod p, k ≠ 0 ∧ l ≠ 0 ∧ k ≠ l ∧ cost S k l = v} := by
    apply (Set.finite_range (fun u : ZMod p × ZMod p ↦ cost S u.1 u.2)).subset
    rintro v ⟨i, j, _, _, _, rfl⟩
    exact ⟨(i,j), rfl⟩
  exact csInf_le hf.bddBelow ⟨k,l,hk,hl,hne,rfl⟩

theorem sample_bound (S : Finset (ZMod p)) (hS : 0 < S.card)
    (k l : ZMod p) (hk : k ≠ 0) (hl : l ≠ 0) (hne : k ≠ l)
    (b : ℝ) (hb : ∀ i j : ZMod p, i ≠ 0 → j ≠ 0 → i ≠ j → b ≤ cost S i j) :
    b ≤ radiusSq S * (2 * (S.card : ℝ) ^ 2) := by
  unfold radiusSq
  rw [div_mul_cancel₀ _ (by positivity)]
  refine le_csInf ⟨cost S k l, k,l,hk,hl,hne,rfl⟩ ?_
  rintro v ⟨i,j,hi,hj,hij,rfl⟩
  exact hb i j hi hj hij

theorem norm_le_card (S : Finset (ZMod p)) (k : ZMod p) : ‖W S k‖ ≤ S.card := by
  unfold W
  refine (norm_sum_le _ _).trans ?_
  simp [ZMod.stdAddChar_apply]

theorem energy_nonneg (S : Finset (ZMod p)) (k : ZMod p) : 0 ≤ energy S k := by
  unfold energy
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (norm_le_card S k) _)

theorem cost_upper (S : Finset (ZMod p)) (k l : ZMod p) (hc : 0 < cost S k l) :
    cost S k l + (‖W S k‖ ^ 2 + ‖W S l‖ ^ 2) / 2 + ‖gram S k l‖ ≤ (S.card : ℝ) ^ 2 := by
  have ha := energy_nonneg S k
  have hb := energy_nonneg S l
  have he := le_min ha hb
  unfold cost at *
  obtain ⟨hu,hv⟩ := (mul_pos_iff.mp hc).resolve_right (fun h ↦ he.not_gt h.1)
  have hm : min (energy S k) (energy S l) ≤ Real.sqrt (energy S k * energy S l) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) he ha
  have ham : Real.sqrt (energy S k * energy S l) ≤ (energy S k + energy S l) / 2 := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    nlinarith [sq_nonneg (energy S k - energy S l)]
  have hx' := mul_le_mul_of_nonneg_right hm hv.le
  rw [mul_sub (Real.sqrt _), mul_one, mul_div_cancel₀ _ (hu.trans_le hm).ne'] at hx'
  unfold energy at ham hx' ⊢
  linarith

theorem gram_norm (S : Finset (ZMod p)) (k l : ZMod p) :
    ‖gram S k l‖ ^ 2 =
    (S.card : ℝ) ^ 2 * ‖W S (l-k)‖ ^ 2 + ‖W S k‖ ^ 2 * ‖W S l‖ ^ 2 -
      2 * S.card * T S k l := by
  unfold gram T
  rw [Complex.sq_norm, Complex.normSq_sub, map_mul, map_mul, Complex.normSq_conj,
    Complex.normSq_natCast, map_mul, starRingEnd_self_apply]
  simp only [Complex.normSq_eq_norm_sq]
  rw [show (S.card : ℂ) * W S (l-k) * (W S k * conj (W S l)) =
      (S.card : ℂ) * (W S k * W S (l-k) * conj (W S l)) by ring]
  simp [Complex.mul_re]
  ring

theorem flat_cost (hp7 : 7 ≤ p) {S : Finset (ZMod p)}
    (hc : S.card = (p-1)/2) (hf : Flat S) {k l : ZMod p}
    (hk : k ≠ 0) (hl : l ≠ 0) (_hne : k ≠ l) :
    cost S k l = m p ^ 2 - h p - ‖gram S k l‖ := by
  have hp : (7 : ℝ) ≤ p := by exact_mod_cast hp7
  have e : 0 < m p ^ 2 - h p := by unfold h m; nlinarith
  simp only [cost, energy, size hp7 hc, hf k hk, hf l hl, min_self, ← sq,
    Real.sqrt_sq e.le]
  rw [mul_sub, mul_one, mul_div_cancel₀ _ e.ne']

theorem flat_norm (hp7 : 7 ≤ p) {S : Finset (ZMod p)}
    (hc : S.card = (p-1)/2) (hf : Flat S) {k l : ZMod p}
    (hk : k ≠ 0) (hl : l ≠ 0) (hne : k ≠ l) :
    ‖gram S k l‖ ^ 2 - (h p * Real.sqrt p) ^ 2 =
      -2 * m p * (T S k l + h p / 2) := by
  rw [gram_norm, size hp7 hc, hf _ (sub_ne_zero.mpr (Ne.symm hne)), hf k hk, hf l hl,
    mul_pow, Real.sq_sqrt (by positivity)]
  unfold m h
  ring

end Helix
