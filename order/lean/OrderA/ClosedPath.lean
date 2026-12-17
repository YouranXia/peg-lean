import OrderA.Cap
import OrderA.Spectrum
namespace OrderA
open Letter
theorem mass_counts (w : Word) (r s : ℕ) (hc : Counts r s w) :
    mass w = scale r s := by
  have h : ∀ l : Word, mass l = m a ^ (l.count a) * m b ^ (l.count b) * m c ^ (l.count c) := by
    intro l
    induction l with
    | nil => simp [mass]
    | cons i l ih =>
      rw [show mass (i::l) = m i * mass l by simp [mass], ih]
      cases i <;> simp [pow_succ] <;> ring
  rw [h, hc.1, hc.2.1, hc.2.2, mul_right_comm, ← mul_pow, m_ac]
  rfl

theorem apply_matrix (w : Word) (x y : ℝ) :
    applyW w (x,y) = (P w 0 0 * x + P w 0 1 * y, P w 1 0 * x + P w 1 1 * y) := by
  induction w with
  | nil => simp [applyW]
  | cons i w ih =>
    simp only [applyW, ih, P_cons]
    simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    ring

theorem cap_closed {i : Letter} {w : Word} {r s : ℕ} {d : ℝ}
    (hc : Counts r s w) (hne : w ≠ []) (hd : 0 ≤ d)
    (hb : Cap i i w d) : rho w ≤ d * scale r s := by
  let x := P w 0 1
  let y := rho w - P w 0 0
  have hx : 0 < x := pos_entry w hne
  have he : applyW w (x,y) = (rho w*x,rho w*y) := by
    rw [apply_matrix]
    have h := rad_root w
    simp [Z, Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two] at h
    dsimp [x,y]
    apply Prod.ext
    · dsimp; ring
    · dsimp; linarith only [h]
  have hq := q_pos i
  have hp : 0 < energy i (x,y) := by
    change 0 < y^2+(x-y)^2/q i
    by_cases hy : y = 0
    · rw [hy, sub_zero]; positivity
    · positivity
  have h := hb (x,y)
  rw [he, mass_counts w r s hc, show energy i (rho w*x,rho w*y) =
      rho w ^2 * energy i (x,y) by unfold energy; dsimp; ring, mul_left_comm] at h
  have h2 := le_of_mul_le_mul_right h (mul_pos (m_pos i) hp)
  exact le_of_sq_le_sq h2 (mul_nonneg hd (scale_pos r s).le)
end OrderA
