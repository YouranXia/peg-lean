import OrderA.Model

namespace OrderA
open Letter

/-- Every entry of a word product is nonnegative. -/
theorem nonneg_matrix (w : Word) (i j : Fin 2) : 0 ≤ P w i j := by
  induction w generalizing i with
  | nil =>
    simp only [P, List.map_nil, List.prod_nil, Matrix.one_apply]
    split <;> norm_num
  | cons x w ih =>
    rw [show P (x :: w) = M x * P w by simp [P], Matrix.mul_apply]
    apply Finset.sum_nonneg
    intro k _
    refine mul_nonneg ?_ (ih k)
    have hq : 0 ≤ q x := by cases x <;> norm_num [q]
    fin_cases i <;> fin_cases k <;> simp [M, hq]

/-- The top right entry is strictly positive for every nonempty word. -/
theorem pos_entry (w : Word) (h : w ≠ []) : 0 < P w 0 1 := by
  induction w with
  | nil => exact (h rfl).elim
  | cons x w ih =>
    have hq : 0 < q x := by cases x <;> norm_num [q]
    by_cases hw : w = []
    · subst w
      simpa [P, M] using hq
    · rw [show P (x :: w) = M x * P w by simp [P], Matrix.mul_apply, Fin.sum_univ_two]
      simpa [M] using
        add_pos_of_pos_of_nonneg (ih hw) (mul_nonneg hq.le (nonneg_matrix w 1 1))

/-- The determinant depends only on the letter counts. -/
theorem det_eq (r s : ℕ) (w : Word) (hw : Counts r s w) :
    (P w).det = (-1 : ℝ)^s * 4^r * 2^s := by
  have hdet (u : Word) :
      (P u).det = (-1 : ℝ) ^ u.count a * (-2) ^ u.count b * (-4) ^ u.count c := by
    induction u with
    | nil => simp [P]
    | cons x u ih =>
      rw [show P (x :: u) = M x * P u by simp [P], Matrix.det_mul, ih]
      cases x <;> simp [M, q, Matrix.det_fin_two, pow_succ] <;> ring
  rw [hdet, hw.1, hw.2.1, hw.2.2, mul_right_comm, ← mul_pow]
  rw [show (-1 : ℝ) * (-4) = 4 by norm_num, show (-2 : ℝ) = -1 * 2 by norm_num, mul_pow]
  ring

/-- Nonnegative off-diagonal entries ensure that the discriminant is nonnegative. -/
theorem rad_root (w : Word) : rho w ^ 2 - Z w * rho w + (P w).det = 0 := by
  have hd : 0 ≤ (P w).trace ^ 2 - 4 * (P w).det := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    have hprod := mul_nonneg (nonneg_matrix w 0 1) (nonneg_matrix w 1 0)
    nlinarith only [sq_nonneg (P w 0 0 - P w 1 1), hprod]
  unfold rho rad Z
  linear_combination (Real.sq_sqrt hd) / 4

/-- The trace is the sum of two nonnegative diagonal entries. -/
private theorem trace_nonneg (w : Word) : 0 ≤ Z w := by
  rw [Z, Matrix.trace_fin_two]
  exact add_nonneg (nonneg_matrix w 0 0) (nonneg_matrix w 1 1)

/-- The larger root of the characteristic polynomial is nonnegative. -/
theorem rho_nonneg (w : Word) : 0 ≤ rho w := by
  exact div_nonneg (add_nonneg (trace_nonneg w) (Real.sqrt_nonneg _)) (by norm_num)

/-- At fixed letter counts, strict trace ordering implies strict root ordering. -/
theorem compare_rho (r s : ℕ) (w v : Word) (hw : Counts r s w) (hv : Counts r s v)
    (h : Z w < Z v) : rho w < rho v := by
  have hsq := (sq_le_sq₀ (trace_nonneg w) (trace_nonneg v)).2 h.le
  unfold rho rad
  rw [det_eq r s w hw, det_eq r s v hv]
  exact div_lt_div_of_pos_right
    (add_lt_add_of_lt_of_le h (Real.sqrt_le_sqrt (sub_le_sub hsq le_rfl))) (by norm_num)

end OrderA
