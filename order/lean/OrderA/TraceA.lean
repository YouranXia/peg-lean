import OrderA.Powers
import OrderA.Scalar
namespace OrderA
open Letter

/-- The trace of a single alternating block followed by a run. -/
theorem Z_champ (r s : ℕ) :
    Z (champ r s) = scale r s * (av r + uu s / 2 * dv r) := by
  have hu : uu s = -2 * yy s := by
    unfold uu yy
    ring
  simp only [Z, champ, P_app, P_ac, P_run, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, scale, hu, av, dv]
  generalize al ^ r = x, yy s = y
  simp [lam, mu, facAC, facB, Matrix.trace, Fin.sum_univ_two]
  ring

set_option maxHeartbeats 2500000

/-- The trace of two alternating blocks with opposite orientations. -/
theorem Z_opposite (i j g h : ℕ) :
    Z (ac i ++ run g ++ ca j ++ run h) =
    scale (i+j) (g+h) * evenT i j (uu (g+h)) (25*yy g+16*yy h) := by
  simp only [Z, P_app, P_ac, P_ca, P_run, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, scale, pow_add, ← yy_mul, evenT, av, dv]
  generalize al ^ i = x, al ^ j = y, yy g = u, yy h = v
  simp [lam, mu, facAC, facB, facCA, Matrix.trace, Fin.sum_univ_two]
  ring_nf
  simp only [p_sq]
  ring

/-- The trace of two alternating blocks beginning with `a`. -/
theorem Z_same_a (i j g h : ℕ) :
    Z (ac i ++ run g ++ ac j ++ run h) =
    scale (i+j) (g+h) * evenT i j (uu (g+h)) (-20*(yy g+yy h)) := by
  simp only [Z, P_app, P_ac, P_run, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, scale, pow_add, ← yy_mul, evenT, av, dv]
  generalize al ^ i = x, al ^ j = y, yy g = u, yy h = v
  simp [lam, mu, facAC, facB, Matrix.trace, Fin.sum_univ_two]
  ring_nf
  simp only [p_sq]
  ring

/-- The trace of two alternating blocks beginning with `c`. -/
theorem Z_same_c (i j g h : ℕ) :
    Z (ca i ++ run g ++ ca j ++ run h) =
    scale (i+j) (g+h) * evenT i j (uu (g+h)) (-20*(yy g+yy h)) := by
  simp only [Z, P_app, P_ca, P_run, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, scale, pow_add, ← yy_mul, evenT, av, dv]
  generalize al ^ i = x, al ^ j = y, yy g = u, yy h = v
  simp [lam, mu, facCA, facB, Matrix.trace, Fin.sum_univ_two]
  ring_nf
  simp only [p_sq]
  ring

/-- The trace of two odd alternating blocks separated by runs. -/
theorem Z_odd (i j g h : ℕ) :
    Z (ac i ++ [a] ++ run g ++ ca j ++ [c] ++ run h) =
    scale (i+j+1) (g+h) * oddT i j (uu (g+h)) (-2*(yy g+yy h)) := by
  have pc : p ^ 3 = 5 * p := by
    rw [pow_succ, p_sq]
  simp only [Z, P_app, P_ac, P_ca, P_run, P_cons, P_nil, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, scale, pow_add, pow_one, ← yy_mul, oddT]
  generalize al ^ i = x, al ^ j = y, yy g = u, yy h = v
  simp [lam, facAC, facCA, facB, M, q, Matrix.trace, Fin.sum_univ_two]
  ring_nf
  simp only [pc, p_sq]
  ring
end OrderA
