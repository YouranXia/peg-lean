import Symmetry

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Every admissible endpoint allows at least one unit of extra height. -/
lemma denom_up {d : ℝ} (hd : 1 ≤ d) (n : ℕ) :
    denom n d ≤ denom (n + 1) d := by
  have hp : 0 < d := lt_of_lt_of_le zero_lt_one hd
  rw [← mass_pair hp n 1, denom]
  apply intervalIntegral.integral_mono_on hp.le ((mass_c n d).intervalIntegrable _ _)
    (((mass_c n d).mul (mass_c 1 d)).intervalIntegrable _ _)
  intro x hx
  have h : 1 ≤ mass 1 d x := by
    simp only [mass, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    unfold lo hi
    rw [le_sub_iff_add_le, le_min_iff, add_max]
    exact ⟨max_le (by linarith) (by linarith [hx.2]),
      max_le (by linarith [hx.1]) (by linarith)⟩
  exact le_mul_of_one_le_right (mass_pos n hp hx).le h

/-- The mass from a fixed starting height is bounded by the total path volume. -/
lemma mass_le_denom {d x : ℝ} (hd : 1 ≤ d) (n : ℕ) (hx : x ∈ Icc 0 d) :
    mass n d x ≤ denom n d := by
  cases n with
  | zero => simpa only [mass, denom_zero] using hd
  | succ n =>
    have hp : 0 < d := lt_of_lt_of_le zero_lt_one hd
    obtain ⟨hw, ha, hb⟩ := valid hp hx
    rw [mass]
    refine le_trans ?_ (denom_up hd n)
    apply intervalIntegral.integral_mono_interval ha hw.le hb _
      ((mass_c n d).intervalIntegrable _ _)
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hy ↦
      (mass_pos n hp ⟨hy.1.le, hy.2⟩).le

/-- Two more steps multiply total path volume by a factor between one and four. -/
lemma ratio_bounds {d : ℝ} (hd : 1 ≤ d) (n : ℕ) :
    1 ≤ ratio d n ∧ ratio d n ≤ 4 := by
  have hp : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have h := denom_pos (2 * n) hp
  unfold ratio
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
  constructor
  · rw [le_div_iff₀ h, one_mul]
    exact (denom_up hd (2 * n)).trans (denom_up hd (2 * n + 1))
  · rw [div_le_iff₀ h]
    linarith only [denom_next hp (2 * n), denom_next hp (2 * n + 1)]

#print axioms denom_up
#print axioms mass_le_denom
#print axioms ratio_bounds

end
end Slit
