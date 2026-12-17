import OrderA.ConstantsA
noncomputable section
namespace OrderA
open Letter

/-- The normalized matrix for an alternating block beginning with `a`. -/
def facAC (x : ℝ) : Mat :=
  !![(5-p+(5+p)*x)/10, (2*p/5)*(1-x); (p/10)*(1-x), (5+p+(5-p)*x)/10]

/-- The normalized matrix for an alternating block beginning with `c`. -/
def facCA (x : ℝ) : Mat :=
  !![(5+2*p+(5-2*p)*x)/10, (p/10)*(1-x); (p/10)*(1-x), (5-2*p+(5+2*p)*x)/10]

/-- The normalized matrix for a run of `b`. -/
def facB (y : ℝ) : Mat :=
  !![(2-y/2)/3, (2+y)/3; (1+y/2)/3, (1-y)/3]

/-- Closed form of the product for `n` copies of `ac`. -/
theorem P_ac (n : ℕ) : P (ac n) = (lam ^ n) • facAC (al ^ n) := by
  induction n with
  | zero =>
    rw [ac_zero, P_nil, pow_zero, pow_zero, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [facAC, Matrix.one_apply]
  | succ n ih =>
    rw [ac_succ, P_cons, P_cons, ih, Matrix.mul_smul, Matrix.mul_smul,
      pow_succ, pow_succ, mul_smul]
    apply congrArg (fun t : Mat ↦ lam ^ n • t)
    generalize al ^ n = x
    have h := lam_al
    unfold lam mu at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, q, facAC, Matrix.mul_apply, Fin.sum_univ_two, lam]
    · linear_combination (1+x)/10 * p_sq - (5+p)*x/10 * h
    · linear_combination -4*(1+x)/10 * p_sq + 4*p*x/10 * h
    · linear_combination -(1+x)/10 * p_sq + p*x/10 * h
    · linear_combination -(1+x)/10 * p_sq - (5-p)*x/10 * h

/-- Closed form of the product for `n` copies of `ca`. -/
theorem P_ca (n : ℕ) : P (ca n) = (lam ^ n) • facCA (al ^ n) := by
  induction n with
  | zero =>
    rw [ca_zero, P_nil, pow_zero, pow_zero, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [facCA, Matrix.one_apply]
  | succ n ih =>
    rw [ca_succ, P_cons, P_cons, ih, Matrix.mul_smul, Matrix.mul_smul,
      pow_succ, pow_succ, mul_smul]
    apply congrArg (fun t : Mat ↦ lam ^ n • t)
    generalize al ^ n = x
    have h := lam_al
    unfold lam mu at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, q, facCA, Matrix.mul_apply, Fin.sum_univ_two, lam]
    · linear_combination -2*(1+x)/10 * p_sq - (5-2*p)*x/10 * h
    · linear_combination -(1+x)/10 * p_sq + p*x/10 * h
    · linear_combination -(1+x)/10 * p_sq + p*x/10 * h
    · linear_combination 2*(1+x)/10 * p_sq - (5+2*p)*x/10 * h

/-- Closed form of the product for `n` copies of `b`. -/
theorem P_run (n : ℕ) : P (run n) = ((2:ℝ)^n) • facB (yy n) := by
  induction n with
  | zero =>
    rw [run_zero, P_nil, pow_zero, yy_zero, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [facB, Matrix.one_apply]
  | succ n ih =>
    rw [run_succ, P_cons, ih, Matrix.mul_smul, pow_succ, yy_succ, mul_smul]
    apply congrArg (fun t : Mat ↦ (2 : ℝ) ^ n • t)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, q, facB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
end OrderA
