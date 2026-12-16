import MassOrder
import AverageSquare
import Insertions

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

open Filter Topology

/-- Normalize an even iterate to have integral one. -/
def evenDens (d : ℝ) (n : ℕ) (x : ℝ) := mass (2*n) d x / denom (2*n) d

/-- Gram matrix of the normalized iterates. -/
def gramSeq (d : ℝ) (i j : ℕ) :=
  denom (2*(i+j)) d / (denom (2*i) d * denom (2*j) d)

def smooth (d : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ y in lo x..hi d x, f y

def oddDens (d : ℝ) (n : ℕ) := smooth d (evenDens d n)

variable {d : ℝ}

lemma evenDens_c (d : ℝ) (n : ℕ) : Continuous (evenDens d n) :=
  (mass_c _ _).div_const _

lemma oddDens_c (d : ℝ) (n : ℕ) : Continuous (oddDens d n) :=
  avg_c d (evenDens_c _ _)

lemma evenDens_pair (hd : 0 < d) (i j : ℕ) :
    (∫ x in (0:ℝ)..d, evenDens d i x * evenDens d j x) = gramSeq d i j := by
  unfold evenDens gramSeq
  simp_rw [div_mul_div_comm]
  rw [intervalIntegral.integral_div,mass_pair hd,Nat.mul_add]

lemma gramSeq_swap (d : ℝ) (i j : ℕ) : gramSeq d i j = gramSeq d j i := by
  unfold gramSeq
  rw [Nat.add_comm i j,mul_comm (denom (2*i) d)]

lemma gramSeq_up (hd : 0 < d) (i : ℕ) : Monotone (gramSeq d i) := by
  apply monotone_nat_of_le_succ
  intro j
  have h := ratio_mono hd (show j ≤ i+j by omega)
  unfold ratio at h
  rw [div_le_div_iff₀ (denom_pos _ hd) (denom_pos _ hd)] at h
  unfold gramSeq
  rw [← Nat.add_assoc i j 1,div_le_div_iff₀
    (mul_pos (denom_pos _ hd) (denom_pos _ hd)) (mul_pos (denom_pos _ hd) (denom_pos _ hd))]
  linarith only [mul_le_mul_of_nonneg_left h (denom_pos (2*i) hd).le]

lemma gramSeq_diag (hd : 0 < d) : Monotone (fun i ↦ gramSeq d i i) := by
  intro i j hij
  exact (gramSeq_up hd i hij).trans ((gramSeq_swap d i j).le.trans (gramSeq_up hd j hij))

lemma gramSeq_bound (hd : 1 ≤ d) (i j : ℕ) : gramSeq d i j ≤ 1 := by
  have hd' : 0 < d := by linarith
  rw [← evenDens_pair hd' i j]
  calc
    _ ≤ ∫ x in (0:ℝ)..d, evenDens d j x := by
      apply intervalIntegral.integral_mono_on hd'.le
        (((evenDens_c d i).mul (evenDens_c d j)).intervalIntegrable _ _)
        ((evenDens_c d j).intervalIntegrable _ _)
      intro x hx
      apply mul_le_of_le_one_left (div_nonneg (mass_pos _ hd' hx).le (denom_pos _ hd').le)
      exact (div_le_one (denom_pos _ hd')).mpr (mass_le_denom hd _ hx)
    _ = _ := by
      unfold evenDens
      rw [intervalIntegral.integral_div]
      exact div_self (denom_pos _ hd').ne'

lemma gramSeq_diff (hd : 0 < d) (i j : ℕ) :
    (∫ x in (0:ℝ)..d, (evenDens d i x - evenDens d j x)^2) =
      gramSeq d i i - 2*gramSeq d i j + gramSeq d j j := by
  have h₁ : Continuous (fun x ↦ evenDens d i x * evenDens d i x) :=
    (evenDens_c _ _).mul (evenDens_c _ _)
  have h₂ : Continuous (fun x ↦ 2*(evenDens d i x * evenDens d j x)) :=
    continuous_const.mul ((evenDens_c _ _).mul (evenDens_c _ _))
  have h₃ : Continuous (fun x ↦ evenDens d j x * evenDens d j x) :=
    (evenDens_c _ _).mul (evenDens_c _ _)
  rw [← evenDens_pair hd i i,← evenDens_pair hd i j,← evenDens_pair hd j j,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;exact h₁.sub h₂)
        (h₃.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  ring

lemma oddDens_diff (hd : 0 < d) {x : ℝ} (hx : x ∈ Icc 0 d) (i j : ℕ) :
    (oddDens d i x - oddDens d j x)^2 ≤
      2*(gramSeq d i i - 2*gramSeq d i j + gramSeq d j j) := by
  unfold oddDens smooth
  rw [← intervalIntegral.integral_sub ((evenDens_c d i).intervalIntegrable _ _)
    ((evenDens_c d j).intervalIntegrable _ _),← gramSeq_diff hd i j]
  exact average_square hd hx ((evenDens_c d i).sub (evenDens_c d j))

lemma oddDens_step (hd : 0 < d) (n : ℕ) (x : ℝ) :
    smooth d (smooth d (oddDens d n)) x = ratio d n * oddDens d (n+1) x := by
  have h₁ := denom_pos (2*n) hd
  have h₂ := denom_pos (2*(n+1)) hd
  have he : ∀ i x, oddDens d i x = mass (2*i+1) d x / denom (2*i) d := by
    intro i y
    unfold oddDens smooth evenDens
    rw [intervalIntegral.integral_div,mass]
  unfold smooth
  simp_rw [he,intervalIntegral.integral_div]
  change mass (2*n+1+1+1) d x / denom (2*n) d = _
  rw [show 2*n+1+1+1 = 2*(n+1)+1 by omega]
  unfold ratio
  field_simp

#print axioms oddDens_diff
#print axioms oddDens_step
end
end Slit
