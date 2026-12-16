import Overlap

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

open Finset

/-- An actual positive principal eigenfunction selected by normalized iteration. -/
structure Principal (d r : ℝ) (φ : ℝ → ℝ) extends Eigen d r φ where
  wide : 1 ≤ d
  pos : ∀ x ∈ Icc 0 d, 0 < φ x
  top : ∀ n, ratio d n ≤ (2*r)^2

theorem principal_exists {d : ℝ} (hd : 1 ≤ d) : ∃ r φ, Principal d r φ := by
  obtain ⟨r,φ,h,hr,hp⟩ := mode_exists_strong hd
  exact ⟨r,φ,h,hd,hp,hr⟩

namespace Principal
variable {d r : ℝ} {φ : ℝ → ℝ} (h : Principal d r φ)
include h
lemma rp : 0 < r := by linarith [h.half]
lemma lt : r < 1 := h.toEigen.strict h.pos h.wide
lemma lower_z (n : ℕ) : 1/256 ≤ zMass d r n := h.toEigen.mass_lower h.pos h.wide n
lemma zstep (i : ℕ) :
    (2*r)^2*zMass d r (2*(i+1)) = ratio d i*zMass d r (2*i) := by
  have hp := h.dp
  have hr := h.rp
  have hn := denom_pos (2*i) hp
  unfold zMass ratio
  rw [show 2*(i+1) = 2*i + 2 by omega,pow_add]
  field_simp
lemma z_even : Antitone (fun i ↦ zMass d r (2*i)) := by
  apply antitone_nat_of_succ_le
  intro i
  have hr := h.rp
  apply le_of_mul_le_mul_left _ (show 0 < (2*r)^2 by positivity)
  rw [h.zstep]
  exact mul_le_mul_of_nonneg_right (h.top i) (by linarith [h.lower_z (2*i)])
lemma upper_z (n : ℕ) : zMass d r n ≤ 2 := by
  have hp := h.dp
  have hr := h.rp
  have he (i : ℕ) : zMass d r (2*i) ≤ 1 := by
    have h0 : zMass d r (2*0) = 1 := by simp [zMass,denom_zero,hp.ne']
    exact (h.z_even (Nat.zero_le i)).trans_eq h0
  obtain ⟨i,hi⟩ : ∃ i, n=2*i ∨ n=2*i+1 := ⟨n/2,by omega⟩
  rcases hi with hn|hn
  · rw [hn];linarith [he i]
  · rw [hn]
    specialize he i
    unfold zMass at *
    rw [div_le_iff₀ (by positivity)] at he ⊢
    rw [pow_succ]
    linarith only [denom_next hp (2*i),he,mul_le_mul_of_nonneg_left h.half
      (show 0 ≤ d*(2*r)^(2*i) by positivity)]

/-- Finite-size, width-independent error for successive even survival ratios. -/
theorem ratio_error (n : ℕ) : (2*r)^2 - ratio d n ≤ 1024 / ((n:ℝ)+1) := by
  have hp := h.dp
  have h0 : zMass d r (2*0) = 1 := by simp [zMass,denom_zero,hp.ne']
  have hstep (i : ℕ) (hi : i ∈ range (n+1)) :
      (2*r)^2 - ratio d n ≤ 256*(2*r)^2*(zMass d r (2*i)-zMass d r (2*(i+1))) := by
    have hm := ratio_mono hp (show i ≤ n from Nat.le_of_lt_succ (mem_range.mp hi))
    have hg := mul_le_mul_of_nonneg_left (h.lower_z (2*i)) (sub_nonneg.mpr (h.top i))
    linarith only [hm,hg,h.zstep i]
  have hs := sum_le_sum hstep
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,← mul_sum,
    sum_range_sub' (fun i ↦ zMass d r (2*i)),h0] at hs
  rw [le_div_iff₀ (by positivity),mul_comm]
  have hsq : (2*r)^2 ≤ 4 := by nlinarith only [h.half,h.lt]
  have ht := mul_nonneg (sq_nonneg (2*r)) (show 0 ≤ zMass d r (2*(n+1)) by
    linarith [h.lower_z (2*(n+1))])
  linarith only [hs,hsq,ht]

end Principal
#print axioms principal_exists
#print axioms Principal.upper_z
#print axioms Principal.ratio_error
end
end Slit
