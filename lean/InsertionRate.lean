import LagForm
import ResidualEnergy
import Polarize
import BudgetSum

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

open Finset

def horizontal (n : ℕ) (d : ℝ) := objective n d - 2*(n:ℝ)/3 - vertical n d
def leadStep (m : ℕ) (d : ℝ) := 4/15*(2*denom m d-denom (m+1) d)

variable {d r : ℝ} {φ : ℝ → ℝ} (h : Principal d r φ)
include h
lemma Principal.insertion_error (j k : ℕ) :
    |leadStep (j+k) d - entry d j k| ≤
      129*((budget d r j)^2+(budget d r k)^2)*(2*r)^(j+k) := by
  have hp := h.dp
  have hr := h.rp
  have ht := form_mixed hp (density_c d r j) (density_c d r k)
  rw [work_scaled hp,abs_div,abs_of_pos (by positivity : 0 < (2*r)^(j+k))] at ht
  apply (div_le_iff₀ (by positivity : 0 < (2*r)^(j+k))).mp
  apply ht.trans
  linarith only [h.residual_energy j,h.residual_energy k]

theorem Principal.insertions_sum (m : ℕ) :
    |((m+1:ℕ):ℝ)*leadStep m d - horizontal (m+1) d*denom (m+1) d| ≤
      50000000000000*(((m+1:ℕ):ℝ)/d^2+d^2)*(2*r)^m := by
  have hr := h.rp
  have ht : horizontal (m+1) d*denom (m+1) d =
      ∑ j ∈ range (m+1), entry d j (m+1-1-j) := horizontal_identity h.dp _
  rw [ht,show ((m+1:ℕ):ℝ)*leadStep m d = ∑ _j ∈ range (m+1), leadStep m d by simp,
    ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.budget_sum (m+1)) (by positivity : 0 ≤ (2*r)^m))
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  have hs := h.insertion_error j (m+1-1-j)
  rw [show j + (m+1-1-j) = m by omega] at hs
  exact hs

#print axioms Principal.insertions_sum

end
end Slit
