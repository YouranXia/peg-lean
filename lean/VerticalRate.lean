import OddDecay
import MomentRate
import Result

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- The actual finite chain, without a spectral premise.  This error is O(n^(1/4))
on every closed subinterval of the n^(1/4) scale. -/
theorem vertical_rate {d : ℝ} (hd : 16 ≤ d) (n : ℕ) :
    |vertical n d - B*d^2| ≤ 3000000*(d + d^5/((n:ℝ)+1)) := by
  obtain ⟨r,φ,h⟩ := principal_exists (show 1 ≤ d by linarith)
  have hp := h.dp
  have hn := denom_pos n hp
  have ht := h.moment_rate n
  unfold momentCost at ht
  rw [mul_div_assoc (1200000:ℝ) (d^4)] at ht
  have hh : d^4/((n:ℝ)+1) ≤ d^5/((n:ℝ)+1) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [show (5:ℕ) = 4+1 from rfl,pow_succ]
    exact le_mul_of_one_le_right (by positivity) h.wide
  have hm := mul_le_mul_of_nonneg_right hh hn.le
  apply le_of_mul_le_mul_right _ hn
  rw [← abs_of_pos hn,← abs_mul,sub_mul,abs_of_pos hn,vertical_identity hp,abs_le]
  obtain ⟨ha,hb⟩ := abs_le.mp ht
  obtain ⟨hc,he⟩ := abs_le.mp (h.cross_rate hd n)
  rw [mul_div_assoc (1024:ℝ) (d^5)] at hc he
  constructor <;> linarith only [ha,hb,hc,he,hm,mul_pos hp hn,
    mul_nonneg (show 0 ≤ d^5/((n:ℝ)+1) by positivity) hn.le]

theorem vertical_window (n : ℕ) {d L : ℝ} (hd : 16 ≤ d) (hr : 0 < root4 n)
    (hu : d ≤ L*root4 n) :
    |vertical n d - B*d^2| ≤ 3000000*(L+L^5)*root4 n := by
  have hd' : 0 < d := by linarith
  have ht : d^5/((n:ℝ)+1) ≤ L^5*root4 n := by
    have hn : 0 < (n:ℝ) := by rw [← root4_four n]; positivity
    apply (div_le_div_of_nonneg_left (show 0 ≤ d^5 by positivity) hn (by linarith : (n:ℝ) ≤ (n:ℝ)+1)).trans
    rw [div_le_iff₀ hn,← root4_four n]
    exact (pow_le_pow_left₀ hd'.le hu 5).trans_eq (by ring)
  linarith only [vertical_rate hd n,ht,hu]

#print axioms vertical_rate
#print axioms vertical_window

end
end Slit
