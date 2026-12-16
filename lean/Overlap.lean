import PeakWindow
import SquareBarrier
import OverlapMass
import ModeExists

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

variable {d r : ℝ} {φ : ℝ → ℝ}

/-- Compare on a subinterval. At every possible point of violation the entire
allowed averaging window must stay in that subinterval. -/
lemma Eigen.barrier_le (h : Eigen d r φ) (hp : ∀ x ∈ Icc 0 d, 0 < φ x) (hr : r ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ d) {f : ℝ → ℝ} (hf : Continuous f)
    (hsub : ∀ x ∈ Icc a b, φ x < f x → a ≤ lo x ∧ hi d x ≤ b ∧
      2*f x < ∫ y in lo x..hi d x, f y) :
    ∀ x ∈ Icc a b, f x ≤ φ x := by
  intro x hx
  by_contra! hv
  have hc : Continuous (fun y ↦ f y - φ y) := hf.sub h.cont
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ hc.continuousOn
  have hv' : φ z < f z := sub_pos.mp ((sub_pos.mpr hv).trans_le (hmax hx))
  obtain ⟨hl,hu,ht⟩ := hsub z hz hv'
  have hz' : z ∈ Icc 0 d := ⟨ha.trans hz.1,hz.2.trans hb⟩
  have hw := (valid h.dp hz').1
  have hle : (∫ y in lo z..hi d z, f y - φ y) ≤ ∫ _ in lo z..hi d z, f z - φ z :=
    intervalIntegral.integral_mono_on hw.le (hc.intervalIntegrable _ _) intervalIntegrable_const
      (fun _ hy ↦ hmax (show _ ∈ Icc a b from ⟨hl.trans hy.1,hy.2.trans hu⟩))
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (h.cont.intervalIntegrable _ _),
    h.eqn z hz', intervalIntegral.integral_const,smul_eq_mul] at hle
  have hw' : hi d z - lo z ≤ 2 := by
    unfold lo hi
    linarith only [min_le_right d (z+1),le_max_right (0:ℝ) (z-1)]
  linarith only [ht,hle,mul_le_mul_of_nonneg_right hw' (sub_pos.mpr hv').le,
    mul_le_mul_of_nonneg_right hr (hp z hz').le]

lemma Eigen.central (h : Eigen d r φ) (hp : ∀ x ∈ Icc 0 d, 0 < φ x) (hd : 1 ≤ d) :
    ∀ z ∈ Icc 0 d, ∀ x ∈ Icc (d/4) (3*d/4), φ z/64 ≤ φ x := by
  intro z hz x hx
  have hd' := h.dp
  have hφ := hp z hz
  have hr := (h.strict hp hd).le
  let C := φ z/(4*d^2)
  have hc : 0 < C := by unfold C; positivity
  have hcd : C*d^2 = φ z/4 := by unfold C; field_simp
  obtain ⟨a,b,ha,_,hb,hw,hp'⟩ := h.window_peak hp hd hz
  have lower : ∀ y : ℝ, d/4 ≤ y → φ z/64 ≤ C*y^2 := by
    intro y hy
    have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy 2) hc.le
    linarith only [ht,hcd]
  have upper : ∀ y : ℝ, 0 ≤ y → y ≤ d → C*y^2 ≤ φ z/4 := by
    intro y hy hy'
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hy' 2) hc.le).trans_eq hcd
  by_cases hxb : x ≤ b
  · apply (lower x hx.1).trans
    apply h.barrier_le hp hr (a:=0) (b:=b) le_rfl hb
      (f:=fun y ↦ C*y^2) (by fun_prop) _ x ⟨by linarith [hx.1],hxb⟩
    intro y hy hbad
    have hya : y < a := by
      by_contra! hu
      exact (not_lt_of_ge ((upper y hy.1 (hy.2.trans hb)).trans (hp' y ⟨hu,hy.2⟩))) hbad
    refine ⟨le_max_left _ _,(min_le_right _ _).trans (by linarith),?_⟩
    rw [intervalIntegral.integral_const_mul,mul_left_comm]
    exact mul_lt_mul_of_pos_left (left_square hy.1 (by linarith)) hc
  · apply (lower (d-x) (by linarith [hx.2])).trans
    apply h.barrier_le hp hr (a:=a) (b:=d) ha le_rfl
      (f:=fun y ↦ C*(d-y)^2) (by fun_prop) _ x ⟨by linarith,by linarith [hx.2]⟩
    intro y hy hbad
    have hyb : b < y := by
      by_contra! hu
      exact (not_lt_of_ge ((upper (d-y) (by linarith [hy.2]) (by linarith [hy.1])).trans
        (hp' y ⟨hy.1,hu⟩))) hbad
    refine ⟨le_trans (by linarith : a ≤ y-1) (le_max_right _ _),min_le_left _ _,?_⟩
    rw [intervalIntegral.integral_const_mul,mul_left_comm]
    exact mul_lt_mul_of_pos_left (right_square hy.2 (by linarith)) hc

theorem Eigen.overlap (h : Eigen d r φ) (hp : ∀ x ∈ Icc 0 d, 0 < φ x) (hd : 1 ≤ d) :
    1/128 ≤ (avg d φ)^2 :=
  h.overlap_of_central hp (h.central hp hd)

theorem Eigen.mass_lower (h : Eigen d r φ) (hp : ∀ x ∈ Icc 0 d, 0 < φ x)
    (hd : 1 ≤ d) (n : ℕ) : 1/256 ≤ zMass d r n := by
  linarith only [h.overlap hp hd,h.lower n]

#print axioms Eigen.overlap
#print axioms Eigen.mass_lower
end
end Slit
