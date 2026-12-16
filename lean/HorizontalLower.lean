import EntryLower
import InsertionRate

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

open Finset

def hFloor : ℝ := 1/(1024*40960^2)
lemma hFloor_pos : 0 < hFloor := by unfold hFloor; positivity

theorem horizontal_lower {d : ℝ} (hd : 1 ≤ d) (n : ℕ) :
    hFloor*((n:ℝ)/d^3) ≤ horizontal n d := by
  obtain ⟨r,φ,h⟩ := principal_exists hd
  have hp := h.dp
  have hr := h.rp
  have hs : (∑ j ∈ range n, entry d j (n-1-j)) = horizontal n d * denom n d :=
    (horizontal_identity hp n).symm
  have hn : (n:ℝ)*((2*r)^(n-1)/(256*(40960*d)^2)) ≤ horizontal n d*denom n d := by
    rw [← hs]
    have he := sum_le_sum (s:=range n) (f:=fun _ ↦ (2*r)^(n-1)/(256*(40960*d)^2))
      (g:=fun j ↦ entry d j (n-1-j)) (fun j hj ↦ by
        have hk := mem_range.mp hj
        have ht := h.entry_lower j (n-1-j)
        rw [show j+(n-1-j)=n-1 by omega] at ht
        exact ht)
    simpa only [sum_const,card_range,nsmul_eq_mul] using he
  have hm : denom n d ≤ 4*d*(2*r)^(n-1) := by
    have hz := h.upper_z n
    unfold zMass at hz
    rw [div_le_iff₀ (by positivity)] at hz
    cases n with
    | zero => simp only [Nat.zero_sub,pow_zero] at *; linarith
    | succ m =>
      rw [Nat.add_sub_cancel]
      rw [pow_succ] at hz
      linarith only [hz,mul_le_mul_of_nonneg_left h.lt.le (show 0 ≤ d*(2*r)^m by positivity)]
  apply le_of_mul_le_mul_right _ (denom_pos n hp)
  exact (mul_le_mul_of_nonneg_left hm (show 0 ≤ hFloor*((n:ℝ)/d^3) by
    have := hFloor_pos;positivity)).trans ((show hFloor*((n:ℝ)/d^3)*(4*d*(2*r)^(n-1)) =
      (n:ℝ)*((2*r)^(n-1)/(256*(40960*d)^2)) by unfold hFloor; field_simp;ring).le.trans hn)

#print axioms horizontal_lower

end
end Slit
