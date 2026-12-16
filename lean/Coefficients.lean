import Scale

set_option autoImplicit false
namespace Slit
noncomputable section

/-- e = 1 - λ, u = h² ‖(Gφ)'‖² and y is the conditional exit moment.
The comparison assumptions apply at a single width. -/
structure Mode (L h η v : ℝ) where
  e : ℝ
  u : ℝ
  y : ℝ
  L1 : 1 ≤ L
  hp : 0 < h
  h1 : h ≤ 1
  ep : 0 < e
  ehalf : e ≤ 1/2
  rayleigh : 6*e ≤ Real.pi^2*h^2
  poincare : Real.pi^2*h^2*(1-2*e) ≤ (1+2*h)^2*u
  energy : u ≤ 6*e
  weighted : |(1-e)*η-4/15*e| ≤ L*(6*e-u)
  exitMoment : e*(y-v/2) = h^2/3
  exitLower : 1/4 ≤ y
  exitUpper : y ≤ (1/2+h)^2

variable {L h η v : ℝ}

lemma piBounds : 9 ≤ Real.pi^2 ∧ Real.pi^2 ≤ 16 := by
  constructor <;> nlinarith [Real.pi_gt_three,Real.pi_lt_four]

lemma Mode.defect (s : Mode L h η v) :
    Real.pi^2*h^2 - s.u ≤ 224*h^3 := by
  have hp := s.hp
  have h2 : h^2 ≤ h := by nlinarith [s.h1]
  have he : Real.pi^2*h^2 ≤ 16*h^2 :=
    mul_le_mul_of_nonneg_right piBounds.2 (sq_nonneg h)
  have hu : s.u ≤ Real.pi^2*h^2 := s.energy.trans s.rayleigh
  have he' : 2*s.e ≤ 6*h := by linarith [s.rayleigh]
  have hg : (1+2*h)^2 - 1 ≤ 8*h := by nlinarith
  have ht := mul_le_mul_of_nonneg_left hu (show 0 ≤ (1+2*h)^2 - 1 by nlinarith)
  have hq := mul_le_mul_of_nonneg_right (add_le_add he' hg)
    (show 0 ≤ Real.pi^2*h^2 by positivity)
  have hj := mul_le_mul_of_nonneg_left he hp.le
  nlinarith only [s.poincare,ht,hq,hj]

def Acost (L : ℝ) := 448*L+40

theorem Mode.horizontal (s : Mode L h η v) : |η-A*h^2| ≤ Acost L*h^3 := by
  have hp := s.hp
  have hl : 0 < L := by linarith [s.L1]
  have he : Real.pi^2*h^2 ≤ 16*h^2 :=
    mul_le_mul_of_nonneg_right piBounds.2 (sq_nonneg h)
  have hw : |(1-s.e)*η-4/15*s.e| ≤ L*(224*h^3) :=
    s.weighted.trans (mul_le_mul_of_nonneg_left (by linarith [s.defect,s.rayleigh]) hl.le)
  have he' : s.e ≤ 3*h := by nlinarith [s.h1,s.rayleigh]
  have h₁ : |4/15*s.e - A*h^2| ≤ 10*h^3 := by
    unfold A
    rw [abs_le]
    constructor <;> nlinarith only [s.rayleigh,s.defect,s.energy,show 0 ≤ h^3 by positivity]
  have ha : A ≤ 1 := by unfold A; linarith [piBounds.2]
  have h₂ : |s.e*A*h^2| ≤ 3*h^3 := by
    have ha' := Apos
    have he₀ := s.ep
    rw [abs_of_nonneg (by positivity),pow_succ h 2,mul_comm (h^2),← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right he₀.le ha).trans he') (by positivity)
  have h₃ : |(1-s.e)*(η-A*h^2)| ≤ (224*L+13)*h^3 := by
    rw [show (1-s.e)*(η-A*h^2) =
      ((1-s.e)*η-4/15*s.e) + (4/15*s.e-A*h^2) + s.e*A*h^2 by ring]
    apply (abs_add_le _ _).trans
    apply (add_le_add ((abs_add_le _ _).trans (add_le_add hw h₁)) h₂).trans
    exact le_of_eq (by ring)
  rw [abs_mul,abs_of_pos (by linarith [s.ehalf] : 0 < 1-s.e)] at h₃
  have h₄ := mul_le_mul_of_nonneg_right s.ehalf (abs_nonneg (η-A*h^2))
  unfold Acost
  nlinarith only [h₃,h₄,show 0 ≤ h^3 by positivity]

lemma Mode.exit (s : Mode L h η v) :
    2 ≤ Real.pi^2*(s.y-v/2) ∧ Real.pi^2*(s.y-v/2) ≤ 2+27*h := by
  have hp := s.hp
  have he := s.ep
  have hd : 0 ≤ s.y-v/2 := nonneg_of_mul_nonneg_right
    (le_trans (by positivity : (0:ℝ) ≤ h^2/3) s.exitMoment.ge) he
  have h₀ := s.exitMoment
  have ht : Real.pi^2*h^2 ≤ 6*s.e*(1+2*h)^2 + 2*Real.pi^2*h^2*s.e := by
    nlinarith only [s.poincare,mul_le_mul_of_nonneg_left s.energy (sq_nonneg (1+2*h))]
  have h₁ : (1+2*h)^2 ≤ 1+8*h := by nlinarith [s.h1]
  have h₂ : Real.pi^2*h^2 ≤ 16*h := by
    nlinarith [mul_le_mul_of_nonneg_right piBounds.2 (sq_nonneg h),s.h1]
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < h^2 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right s.rayleigh hd,h₀]
  · apply le_of_mul_le_mul_left _ he
    have h₃ := mul_le_mul_of_nonneg_left h₀.le (sq_nonneg Real.pi)
    nlinarith only [ht,h₃,mul_le_mul_of_nonneg_left h₁ he.le,
      mul_le_mul_of_nonneg_left h₂ he.le,mul_nonneg he.le hp.le]

theorem Mode.vertical (s : Mode L h η v) : |v-B| ≤ 6*h := by
  have hp := s.hp
  have h₁ : s.y ≤ 1/4+2*h := by nlinarith [s.h1,s.exitUpper]
  have hp2 : 0 < Real.pi^2 := by positivity
  have hi : 2/Real.pi^2 ≤ s.y-v/2 := by
    rw [div_le_iff₀ hp2]
    nlinarith only [s.exit.1]
  have hlo : s.y-v/2 ≤ 2/Real.pi^2+3*h := by
    apply le_of_mul_le_mul_left _ hp2
    rw [mul_add,mul_div_cancel₀ _ hp2.ne']
    nlinarith only [s.exit.2,mul_le_mul_of_nonneg_right piBounds.1 hp.le]
  unfold B
  rw [abs_le,show (4:ℝ)/Real.pi^2 = 2*(2/Real.pi^2) by ring]
  constructor <;> linarith [s.exitLower]

#print axioms Mode.horizontal
#print axioms Mode.vertical
end
end Slit
