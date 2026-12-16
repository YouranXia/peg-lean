import CoefficientStep

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

def hCost : ℝ := 100000000000000000
lemma hCost_pos : 0 < hCost := by unfold hCost;norm_num

variable {d r : ℝ} {φ : ℝ → ℝ}

theorem Principal.average_error (h : Principal d r φ) (m : ℕ) :
    |horizontal (m+1) d - ((m+1:ℕ):ℝ)*(leadStep m d / denom (m+1) d)| ≤
      12800000000000000*(d + ((m+1:ℕ):ℝ)/d^3) := by
  have hp := h.dp
  have hr := h.rp
  have hn := denom_pos (m+1) hp
  have h₁ : d*(2*r)^m ≤ 256*denom (m+1) d := by
    have hl := h.lower_z (m+1)
    unfold zMass at hl
    rw [le_div_iff₀ (by positivity),pow_succ] at hl
    linarith only [hl,mul_le_mul_of_nonneg_left h.half (show 0 ≤ d*(2*r)^m by positivity)]
  have ht := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ 50000000000000*(d + ((m+1:ℕ):ℝ)/d^3) by positivity)
  have he : (d + ((m+1:ℕ):ℝ)/d^3)*d = ((m+1:ℕ):ℝ)/d^2+d^2 := by field_simp;ring
  rw [← mul_assoc, mul_assoc (50000000000000:ℝ) _ d,he] at ht
  apply le_of_mul_le_mul_right _ hn
  rw [← abs_of_pos hn,← abs_mul,sub_mul,abs_of_pos hn,mul_assoc,div_mul_cancel₀ _ hn.ne',
    abs_sub_comm]
  exact (h.insertions_sum m).trans (ht.trans_eq (by ring))

/-- Uniform horizontal expansion for every width at least one and every positive length. -/
theorem horizontal_rate {d : ℝ} (hd : 1 ≤ d) (n : ℕ) (hn : 1 ≤ n) :
    |horizontal n d - A*((n:ℝ)/d^2)| ≤ hCost*(d+(n:ℝ)/d^3) := by
  obtain ⟨r,φ,h⟩ := principal_exists hd
  have hp := h.dp
  cases n with
  | zero => omega
  | succ m =>
    let a := leadStep m d / denom (m+1) d
    have hm := h.average_error m
    apply (abs_sub_le _ (((m+1:ℕ):ℝ)*a) _).trans
    refine (add_le_add hm (le_refl _)).trans ?_
    have he : |((m+1:ℕ):ℝ)*a - A*(((m+1:ℕ):ℝ)/d^2)| ≤
        300000*(((m+1:ℕ):ℝ)/d^3+1) := by
      rw [show A*(((m+1:ℕ):ℝ)/d^2) = ((m+1:ℕ):ℝ)*(A/d^2) by ring,← mul_sub,abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
      apply (mul_le_mul_of_nonneg_left (h.coefficient_step m) (Nat.cast_nonneg (m+1))).trans_eq
      push_cast
      field_simp
    unfold hCost
    linarith only [hd,he,show 0 ≤ ((m+1:ℕ):ℝ)/d^3 by positivity]

#print axioms horizontal_rate

end
end Slit
