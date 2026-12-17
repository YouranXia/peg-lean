import OrderA.ConstantsA
namespace OrderA
open Letter Kind

/-- Each pair in an alternating word contributes one `a`. -/
@[simp] theorem count_ac_a (i : ℕ) : (ac i).count a = i := by
  induction i <;> simp_all

/-- An alternating word contains no `b`. -/
@[simp] theorem count_ac_b (i : ℕ) : (ac i).count b = 0 := by
  induction i <;> simp_all

/-- Each pair in an alternating word contributes one `c`. -/
@[simp] theorem count_ac_c (i : ℕ) : (ac i).count c = i := by
  induction i <;> simp_all

/-- Reversal interchanges the two alternating words. -/
@[simp] theorem reverse_ac (i : ℕ) : (ac i).reverse = ca i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [ac_succ, ca_end, List.reverse_cons, List.reverse_cons, ih]; simp

/-- The reversed alternating word has one `a` per pair. -/
@[simp] theorem count_ca_a (i : ℕ) : (ca i).count a = i := by
  rw [← reverse_ac, List.count_reverse, count_ac_a]

/-- The reversed alternating word has no `b`. -/
@[simp] theorem count_ca_b (i : ℕ) : (ca i).count b = 0 := by
  rw [← reverse_ac, List.count_reverse, count_ac_b]

/-- The reversed alternating word has one `c` per pair. -/
@[simp] theorem count_ca_c (i : ℕ) : (ca i).count c = i := by
  rw [← reverse_ac, List.count_reverse, count_ac_c]

/-- A run of `b` contains no `a`. -/
@[simp] theorem count_run_a (i : ℕ) : (run i).count a = 0 := by
  induction i <;> simp_all

/-- A run of `b` has the prescribed length. -/
@[simp] theorem count_run_b (i : ℕ) : (run i).count b = i := by
  induction i <;> simp_all

/-- A run of `b` contains no `c`. -/
@[simp] theorem count_run_c (i : ℕ) : (run i).count c = 0 := by
  induction i <;> simp_all

/-- Rotation preserves the three letter counts. -/
theorem rot_counts {w v : Word} {r s : ℕ} (h : List.IsRotated w v)
    (hw : Counts r s w) : Counts r s v := by
  unfold Counts at *
  rwa [← h.perm.count_eq a, ← h.perm.count_eq b, ← h.perm.count_eq c]

/-- A rotation can be absorbed into a bracelet equivalence. -/
theorem rot_brace {w v y : Word} (h : List.IsRotated w v)
    (hv : Brace v y) : Brace w y := by
  exact hv.imp (fun e ↦ h.trans e) (fun e ↦ h.trans e)

/-- Rotation preserves the trace by cyclicity of the matrix product. -/
theorem rot_Z {w v : Word} (h : List.IsRotated w v) : Z w = Z v := by
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.mp h
  rw [List.rotate_eq_drop_append_take hn, Z, Z, P_app, Matrix.trace_mul_comm,
    ← P_app, List.take_append_drop]

/-- A common intertwining matrix for the letters gives reversal invariance. -/
theorem brace_Z {w v : Word} (h : Brace w v) : Z w = Z v := by
  rcases h with h | h
  · exact rot_Z h
  rw [rot_Z h]
  let K : Mat := !![1, 1; 1, 0]
  have rev (t : Word) : P t * K = K * (P t.reverse).transpose := by
    induction t with
    | nil => simp
    | cons x t ih =>
      have hx : M x * K = K * (M x).transpose := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M, K, Matrix.mul_apply, Fin.sum_univ_two]
      rw [P_cons, mul_assoc, ih, ← mul_assoc, hx, mul_assoc, List.reverse_cons,
        P_app, P_cons, P_nil, mul_one, Matrix.transpose_mul]
  have entry (i j : Fin 2) := congrArg (fun A : Mat ↦ A i j) (rev v)
  have h01 := entry 0 1
  have h10 := entry 1 0
  have h11 := entry 1 1
  simp [K, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 h11
  simp only [Z, Matrix.trace_fin_two]
  linarith

/-- The champion has the prescribed counts. -/
theorem champ_counts (r s : ℕ) : Counts r s (champ r s) := by
  simp [Counts, champ]

/-- The proposed runner-up has the prescribed counts. -/
theorem next_counts (r s : ℕ) (hr : 2 ≤ r) (hs : 1 ≤ s) : Counts r s (nextW r s) := by
  simp [Counts, nextW]
  omega

/-- A balanced single block must have an even alternating core. -/
theorem one_shape (r s : ℕ) (x : Block) (h : Counts r s x.word) :
    Brace x.word (champ r s) := by
  obtain ⟨k,n,g⟩ := x
  cases k <;> simp [Counts, Block.word, Block.core] at h
  · have hr : r = n + 1 := by omega
    have hs : s = g := by omega
    subst r s
    exact Or.inl (List.IsRotated.refl _)
  · have hr : r = n + 1 := by omega
    have hs : s = g := by omega
    subst r s
    right
    rw [champ, List.reverse_append, reverse_ac, show (run g).reverse = run g from
      List.reverse_replicate]
    exact List.isRotated_append
  · omega
  · omega

/-- A unit alternating side identifies the runner-up up to rotation and reversal. -/
theorem next_shape (i j s : ℕ) (h : i = 1 ∨ j = 1) (hs : 1 ≤ s) :
    Brace (ac i ++ run 1 ++ ca j ++ run (s-1)) (nextW (i+j) s) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  rcases h with rfl | rfl
  · right
    rw [nextW, Nat.add_comm 1, Nat.add_sub_cancel]
    simpa [List.append_assoc, run] using
      (List.isRotated_append (l := [a]) (l' := [c,b] ++ ca j ++ run t))
  · left
    rw [nextW, Nat.add_sub_cancel]
    simpa [List.append_assoc] using
      (List.isRotated_append (l := ac i ++ [b,c]) (l' := [a] ++ run t))
end OrderA
