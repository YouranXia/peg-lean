import ExitTest
import WeightedAvg

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

variable {d r : ℝ} {φ : ℝ → ℝ}

def firstMass (d : ℝ) (φ : ℝ → ℝ) := ∫ x in (0:ℝ)..d, φ x

def midMoment (d : ℝ) (φ : ℝ → ℝ) :=
  ∫ x in (0:ℝ)..d, φ x*(mid d x)^2

/-- Normalized height variance for the principal mode, with a single power of φ. -/
def vMode (d : ℝ) (φ : ℝ → ℝ) := 2*midMoment d φ / (d^2 * firstMass d φ)

def lostOne (d x : ℝ) := 2 - mass 1 d x
def lostSq (d x : ℝ) :=
  2*((mid d x)^2+1/3) - ∫ y in lo x..hi d x, (mid d y)^2

lemma lostOne_c (d : ℝ) : Continuous (lostOne d) := continuous_const.sub (mass_c 1 d)
lemma lostSq_c (d : ℝ) : Continuous (lostSq d) :=
  (continuous_const.mul ((mid2_c d).add continuous_const)).sub (avg_c d (mid2_c d))

lemma Eigen.first_pos (h : Eigen d r φ) (hp : ∀ x ∈ Icc 0 d, 0 < φ x) :
    0 < firstMass d φ := by
  exact intervalIntegral.integral_pos h.dp h.cont.continuousOn
    (fun x hx ↦ (hp x ⟨hx.1.le,hx.2⟩).le)
    ⟨0,left_mem_Icc.mpr h.dp.le,hp 0 (left_mem_Icc.mpr h.dp.le)⟩

lemma Eigen.first_lost (h : Eigen d r φ) :
    (∫ x in (0:ℝ)..d, φ x * lostOne d x) = 2*(1-r)*firstMass d φ := by
  have h₀ := h.pair (f:=fun _ ↦ (1:ℝ)) continuous_const
  simp only [mul_one] at h₀
  have h₁ : (∫ x in (0:ℝ)..d, φ x * mass 1 d x) = 2*r*firstMass d φ := h₀
  have hf : Continuous (fun x ↦ φ x*mass 1 d x) := h.cont.mul (mass_c _ d)
  unfold lostOne
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;exact h.cont.mul continuous_const) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,h₁]
  unfold firstMass
  ring

lemma Eigen.second_lost (h : Eigen d r φ) :
    (∫ x in (0:ℝ)..d, φ x * lostSq d x) =
      2*((1-r)*midMoment d φ + firstMass d φ /3) := by
  have hf : Continuous (fun x ↦ φ x*(mid d x)^2) := h.cont.mul (mid2_c d)
  have hg : Continuous (fun x ↦ φ x * ∫ y in lo x..hi d x, (mid d y)^2) :=
    h.cont.mul (avg_c d (mid2_c d))
  calc
    _ = ∫ x in (0:ℝ)..d, (2*(φ x*(mid d x)^2) + (2/3)*φ x) -
        φ x*(∫ y in lo x..hi d x, (mid d y)^2) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [lostSq]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub
        (by apply Continuous.intervalIntegrable;
            exact (continuous_const.mul hf).add (continuous_const.mul h.cont))
        (hg.intervalIntegrable _ _),intervalIntegral.integral_add
        (by apply Continuous.intervalIntegrable;exact continuous_const.mul hf)
        (by apply Continuous.intervalIntegrable;exact continuous_const.mul h.cont),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
        h.pair (mid2_c d)]
      unfold midMoment firstMass
      ring

lemma Eigen.exit_bounds (h : Eigen d r φ) (hp : ∀ x ∈ Icc 0 d, 0 < φ x) :
    (d/2)^2*(2*(1-r)*firstMass d φ) ≤ 2*((1-r)*midMoment d φ + firstMass d φ/3) ∧
    2*((1-r)*midMoment d φ + firstMass d φ/3) ≤ (d/2+1)^2*(2*(1-r)*firstMass d φ) := by
  have hs : Continuous (fun x ↦ φ x * lostSq d x) := h.cont.mul (lostSq_c d)
  have hl : ∀ a : ℝ, Continuous (fun x ↦ a*(φ x * lostOne d x)) :=
    fun _ ↦ continuous_const.mul (h.cont.mul (lostOne_c d))
  rw [← h.first_lost, ← h.second_lost, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_mono_on h.dp.le ((hl _).intervalIntegrable _ _)
      (hs.intervalIntegrable _ _)
    intro x hx
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (exit_test h.dp hx).1 (hp _ hx).le
  · apply intervalIntegral.integral_mono_on h.dp.le (hs.intervalIntegrable _ _)
      ((hl _).intervalIntegrable _ _)
    intro x hx
    rw [mul_left_comm ((d/2+1)^2)]
    exact mul_le_mul_of_nonneg_left (exit_test h.dp hx).2 (hp _ hx).le

theorem Eigen.exit_moment (h : Eigen d r φ) (hp : ∀ x ∈ Icc 0 d, 0 < φ x) (hr : r < 1) :
    ∃ y : ℝ, (1-r)*(y-vMode d φ/2) = (1/d)^2/3 ∧ 1/4 ≤ y ∧ y ≤ (1/2+1/d)^2 := by
  have hd := h.dp
  have hi := h.first_pos hp
  have he : 0 < 1-r := by linarith
  obtain ⟨hl,hu⟩ := h.exit_bounds hp
  let y := ((1-r)*midMoment d φ + firstMass d φ/3) / ((1-r)*d^2*firstMass d φ)
  refine ⟨y,?_,?_,?_⟩
  · unfold y vMode
    field_simp
    ring
  · unfold y
    rw [le_div_iff₀ (by positivity)]
    linarith only [hl]
  · unfold y
    rw [div_le_iff₀ (by positivity)]
    rw [show (1/2+1/d)^2*((1-r)*d^2*firstMass d φ) =
        (d/2+1)^2*((1-r)*firstMass d φ) by field_simp]
    linarith only [hu]

theorem Eigen.v_bounds (h : Eigen d r φ) (hp : ∀ x ∈ Icc 0 d, 0 < φ x) :
    0 ≤ vMode d φ ∧ vMode d φ ≤ 1/2 := by
  have hi := h.first_pos hp
  have hd := h.dp
  have hn : 0 ≤ midMoment d φ := intervalIntegral.integral_nonneg hd.le
    (fun x hx ↦ mul_nonneg (hp x hx).le (sq_nonneg _))
  have hu : midMoment d φ ≤ firstMass d φ * (d/2)^2 := by
    unfold midMoment firstMass
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on hd.le
      ((h.cont.mul (mid2_c d)).intervalIntegrable _ _)
      ((h.cont.mul continuous_const).intervalIntegrable _ _)
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (hp _ hx).le
    unfold mid
    nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  unfold vMode
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [hu]

#print axioms Eigen.exit_moment
#print axioms Eigen.v_bounds
end
end Slit
