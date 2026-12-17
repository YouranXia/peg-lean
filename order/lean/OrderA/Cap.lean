import OrderA.ConstantsA

noncomputable section
namespace OrderA
open Letter

def m : Letter → ℝ
  | a => 1793/1000
  | b => 2
  | c => lam / (1793/1000)

def low : Letter → ℝ
  | a => 1793/1000
  | b => 2
  | c => 292/100

def mass (w : Word) : ℝ := (w.map m).prod
def applyW : Word → ℝ × ℝ → ℝ × ℝ
  | [], v => v
  | i::w, v =>
    let z := applyW w v
    (z.1 + q i*z.2, z.1)
def energy (i : Letter) (v : ℝ × ℝ) : ℝ := v.2^2 + (v.1-v.2)^2 / q i
def Cap (i j : Letter) (w : Word) (d : ℝ) : Prop :=
  ∀ v : ℝ × ℝ, m i * energy i (applyW w v) ≤
    (d * mass w)^2 * (m j * energy j v)

theorem low_le (i : Letter) : low i ≤ m i := by
  cases i <;> norm_num [low, m, lam]; linarith [p_lo]
theorem low_pos (i : Letter) : 0 < low i := by cases i <;> norm_num [low]
theorem m_pos (i : Letter) : 0 < m i := (low_pos i).trans_le (low_le i)
theorem q_pos (i : Letter) : 0 < q i := by cases i <;> norm_num [q]
theorem energy_nn (i : Letter) (v : ℝ × ℝ) : 0 ≤ energy i v := by
  have := q_pos i
  unfold energy
  positivity
theorem mass_app (w z : Word) : mass (w ++ z) = mass w * mass z := by
  simp [mass]
theorem apply_app (w z : Word) (v : ℝ × ℝ) :
    applyW (w ++ z) v = applyW w (applyW z v) := by
  induction w with
  | nil => rfl
  | cons x w ih => simp only [List.cons_append, applyW, ih]
theorem Cap.trans {i j k : Letter} {w z : Word} {d e : ℝ}
    (h : Cap i j w d) (g : Cap j k z e) : Cap i k (w ++ z) (d*e) := by
  intro v
  rw [apply_app, mass_app]
  refine (h _).trans ((mul_le_mul_of_nonneg_left (g v) (sq_nonneg _)).trans_eq ?_)
  ring
theorem Cap.weaken {i j : Letter} {w : Word} {d e : ℝ}
    (h : Cap i j w d) (hd : 0 ≤ d) (he : d ≤ e) : Cap i j w e := by
  intro v
  refine (h v).trans ?_
  rw [mul_pow, mul_pow]
  have := m_pos j
  have := energy_nn j v
  gcongr
theorem cap_nil (i : Letter) : Cap i i [] 1 := by
  intro v
  simp [mass,applyW]
theorem m_ac : m a * m c = lam := by norm_num [m]; ring

theorem cap_edge {i j : Letter} {w : Word} {d : ℝ}
    (h : ∀ x y : ℝ,
      (applyW w (x,y)).1^2 + q i*(applyW w (x,y)).2^2 ≤
      (m i * m j * (mass w)^2 * d^2) * (y^2 + (x-y)^2/q j)) :
    Cap i j (i::w) d := by
  rintro ⟨x,y⟩
  have hq := (q_pos i).ne'
  have he : energy i (applyW (i::w) (x,y)) =
      (applyW w (x,y)).1^2 + q i * (applyW w (x,y)).2^2 := by
    simp only [energy, applyW]
    field_simp
    ring
  rw [he, show mass (i::w) = m i * mass w by simp [mass]]
  refine (mul_le_mul_of_nonneg_left (h x y) (m_pos i).le).trans_eq ?_
  unfold energy
  dsimp
  ring

theorem low_prod (w : Word) : 0 ≤ (w.map low).prod ∧ (w.map low).prod ≤ mass w := by
  induction w with
  | nil => simp [mass]
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [show mass (i::w) = m i * mass w by simp [mass]]
    exact ⟨mul_nonneg (low_pos i).le ih.1,
      mul_le_mul (low_le i) ih.2 ih.1 (m_pos i).le⟩

theorem cap_floor {i j : Letter} {w : Word} {d : ℝ}
    (h : ∀ x y : ℝ,
      (applyW w (x,y)).1^2 + q i*(applyW w (x,y)).2^2 ≤
      (low i * low j * (w.map low).prod^2 * d^2) * (y^2 + (x-y)^2/q j)) :
    Cap i j (i::w) d := by
  apply cap_edge
  intro x y
  refine (h x y).trans ?_
  have hi := low_pos i
  have hj := low_pos j
  have hmi := m_pos i
  have hmj := m_pos j
  have hq := q_pos j
  have hm := (low_prod w).1
  have hm' := hm.trans (low_prod w).2
  gcongr
  all_goals first | exact low_le _ | exact (low_prod _).2

theorem quad (A B C x y : ℝ) (ha : 0 < A) (hh : B^2 ≤ 4*A*C) :
    0 ≤ A*x^2 + B*x*y + C*y^2 := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*A by positivity)
  nlinarith only [sq_nonneg (2*A*x+B*y),mul_le_mul_of_nonneg_right hh (sq_nonneg y)]
end OrderA
