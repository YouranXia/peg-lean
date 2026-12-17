import OrderA.Blocks
namespace OrderA
open Letter Kind
noncomputable section
@[simp] theorem P_nil : P [] = 1 := rfl
@[simp] theorem P_cons (x : Letter) (w : Word) : P (x::w) = M x * P w := by
  simp [P]
theorem P_app (u v : Word) : P (u ++ v) = P u * P v := by
  simp [P]
@[simp] theorem ac_zero : ac 0 = [] := rfl
@[simp] theorem ca_zero : ca 0 = [] := rfl
@[simp] theorem ac_succ (i : ℕ) : ac (i+1) = a :: c :: ac i := by
  simp [ac, List.replicate_succ]
@[simp] theorem ca_succ (i : ℕ) : ca (i+1) = c :: a :: ca i := by
  simp [ca, List.replicate_succ]
@[simp] theorem run_zero : run 0 = [] := rfl
@[simp] theorem run_succ (i : ℕ) : run (i+1) = b :: run i := by
  simp [run, List.replicate_succ]
theorem run_add (i j : ℕ) : run (i+j) = run i ++ run j := by
  exact List.replicate_add ..
theorem ac_end (i : ℕ) : ac (i+1) = ac i ++ [a,c] := by
  unfold ac
  rw [List.replicate_add, List.flatten_append]
  rfl
theorem ca_end (i : ℕ) : ca (i+1) = ca i ++ [c,a] := by
  unfold ca
  rw [List.replicate_add, List.flatten_append]
  rfl
theorem p_sq : p^2 = 5 := Real.sq_sqrt (by norm_num)
theorem p_lo : 223606797/100000000 < p := by
  have h : 0 ≤ p := Real.sqrt_nonneg _
  nlinarith [p_sq]
theorem p_hi : p < 223606798/100000000 := by
  nlinarith [p_sq]
theorem lam_pos : 0 < lam := by unfold lam; linarith [p_lo]
theorem scale_pos (r s : ℕ) : 0 < scale r s := by
  unfold scale
  exact mul_pos (pow_pos lam_pos _) (by positivity)
theorem al_pos : 0 < al := by unfold al; linarith [p_hi]
theorem al_lt : al < 1 := by unfold al; linarith [p_lo]
theorem lam_al : lam*al = mu := by
  unfold lam al mu
  linear_combination -3/2 * p_sq
theorem lam_mu : lam*mu = 4 := by
  unfold lam mu
  linear_combination -p_sq
theorem yy_zero : yy 0 = -2 := by simp [yy]
theorem yy_one : yy 1 = 1 := by norm_num [yy]
theorem yy_mul (m n : ℕ) : yy m * yy n = uu (m+n) := by
  unfold yy uu
  rw [pow_add]
  ring
theorem yy_succ (n : ℕ) : yy (n+1) = -yy n/2 := by
  unfold yy
  rw [pow_succ]
  ring
theorem yy_rng (n : ℕ) : -2 ≤ yy n ∧ yy n ≤ 1 := by
  induction n with
  | zero => rw [yy_zero]; norm_num
  | succ n ih => rw [yy_succ]; constructor <;> linarith
theorem yy_pos_rng (n : ℕ) (hn : n ≠ 0) : -1/2 ≤ yy n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [yy_succ]
  linarith [(yy_rng m).2]
end
end OrderA
