import Moments

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

def zMass (d r : ℝ) (n : ℕ) := denom n d / (d*(2*r)^n)
def avg (d : ℝ) (f : ℝ → ℝ) := (∫ x in (0:ℝ)..d, f x)/d

/-- A real eigenfunction in physical height coordinates, normalized to mean square 1. -/
structure Eigen (d r : ℝ) (φ : ℝ → ℝ) : Prop where
  dp : 0 < d
  half : 1/2 ≤ r
  cont : Continuous φ
  eqn : ∀ x ∈ Icc 0 d, (∫ y in lo x..hi d x, φ y) = 2*r*φ x
  unit : (∫ x in (0:ℝ)..d, φ x*φ x) = d

variable {d r : ℝ} {φ : ℝ → ℝ}

lemma Eigen.projection (h : Eigen d r φ) (n : ℕ) :
    (∫ x in (0:ℝ)..d, mass n d x * φ x) = (2*r)^n * (∫ x in (0:ℝ)..d, φ x) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    calc
      _ = ∫ x in (0:ℝ)..d, φ x * ∫ y in lo x..hi d x, mass n d y := by
        apply intervalIntegral.integral_congr
        intro x _
        exact mul_comm _ _
      _ = _ := by
        rw [symmetric h.dp h.cont (mass_c n d),pow_succ',mul_assoc,← ih,
          ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le h.dp.le]
        intro x hx
        dsimp only
        rw [h.eqn x hx]
        ring

lemma Eigen.even (h : Eigen d r φ) (n : ℕ) :
    (avg d φ)^2 ≤ zMass d r (2*n) := by
  have hd := h.dp
  have hr : 0 < r := by linarith [h.half]
  let a := (2*r)^n * avg d φ
  have hm : Continuous (fun x => mass n d x * mass n d x) := (mass_c _ d).mul (mass_c _ d)
  have hg : Continuous (fun x => 2*a*(mass n d x * φ x)) :=
    continuous_const.mul ((mass_c _ d).mul h.cont)
  have hf : Continuous (fun x => a^2*(φ x * φ x)) := continuous_const.mul (h.cont.mul h.cont)
  have he : 0 ≤ denom (n+n) d - 2*a*((2*r)^n*(∫ x in (0:ℝ)..d, φ x)) + a^2*d := by
    rw [← mass_pair hd n n,← h.projection,← intervalIntegral.integral_const_mul]
    have hu := h.unit
    have hu' : a^2*d = ∫ x in (0:ℝ)..d, a^2*(φ x*φ x) := by
      rw [intervalIntegral.integral_const_mul,hu]
    rw [hu',← intervalIntegral.integral_sub (hm.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;exact hm.sub hg)
        (hf.intervalIntegrable _ _)]
    apply intervalIntegral.integral_nonneg hd.le
    intro x _
    nlinarith only [sq_nonneg (mass n d x-a*φ x)]
  have heq : (2*r)^n * (∫ x in (0:ℝ)..d, φ x) = a*d := by
    unfold a avg
    field_simp
  rw [heq] at he
  unfold zMass
  rw [two_mul,pow_add,le_div_iff₀ (by positivity)]
  unfold a at he
  nlinarith only [he]

/-- Monotonicity of the unscaled survival probability handles odd lengths. -/
lemma Eigen.lower (h : Eigen d r φ) (n : ℕ) : (avg d φ)^2/2 ≤ zMass d r n := by
  have hd := h.dp
  have hr : 0 < r := by linarith [h.half]
  obtain ⟨j,hj⟩ : ∃ j, n=2*j ∨ n+1=2*j := ⟨(n+1)/2,by omega⟩
  have he := h.even j
  rcases hj with h₁|h₁
  · rw [h₁];linarith [sq_nonneg (avg d φ)]
  · rw [← h₁] at he
    unfold zMass at *
    rw [le_div_iff₀ (by positivity)] at he ⊢
    rw [pow_succ (2*r) n] at he
    have hw := mul_le_mul_of_nonneg_left h.half
      (show 0 ≤ (avg d φ)^2*d*(2*r)^n by positivity)
    nlinarith only [he,hw,denom_next hd n]

#print axioms Eigen.lower
end
end Slit
