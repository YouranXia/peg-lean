import Exit
import Rayleigh
import ModeExists

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

lemma exit_numeric {h e y v : ℝ} (hp : 0 < h) (h1 : h ≤ 1) (he : 0 < e)
    (ray : 6*e ≤ Real.pi^2*h^2)
    (loe : Real.pi^2*h^2*(1-2*e) ≤ (1+2*h)^2*(6*e))
    (hm : e*(y-v/2) = h^2/3) :
    2 ≤ Real.pi^2*(y-v/2) ∧ Real.pi^2*(y-v/2) ≤ 2+27*h := by
  have hd : 0 ≤ y-v/2 := nonneg_of_mul_nonneg_right
    (le_trans (by positivity : (0:ℝ) ≤ h^2/3) hm.ge) he
  have h₀ := hm
  have ht : Real.pi^2*h^2 ≤ 6*e*(1+2*h)^2 + 2*Real.pi^2*h^2*e := by
    nlinarith only [loe]
  have h₁ : (1+2*h)^2 ≤ 1+8*h := by nlinarith [h1]
  have h₂ : Real.pi^2*h^2 ≤ 16*h := by
    nlinarith [mul_le_mul_of_nonneg_right piBounds.2 (sq_nonneg h),h1]
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < h^2 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right ray hd,h₀]
  · apply le_of_mul_le_mul_left _ he
    have h₃ := mul_le_mul_of_nonneg_left h₀.le (sq_nonneg Real.pi)
    nlinarith only [ht,h₃,mul_le_mul_of_nonneg_left h₁ he.le,
      mul_le_mul_of_nonneg_left h₂ he.le,mul_nonneg he.le hp.le]

lemma height_numeric {h y v : ℝ} (hp : 0 < h) (h1 : h ≤ 1) (yl : 1/4 ≤ y)
    (yu : y ≤ (1/2+h)^2) (hx : 2 ≤ Real.pi^2*(y-v/2) ∧ Real.pi^2*(y-v/2) ≤ 2+27*h) :
    |v-B| ≤ 6*h := by
  have h₁ : y ≤ 1/4+2*h := by nlinarith [h1,yu]
  have hp2 : 0 < Real.pi^2 := by positivity
  have hi : 2/Real.pi^2 ≤ y-v/2 := by
    rw [div_le_iff₀ hp2]
    nlinarith only [hx.1]
  have hlo : y-v/2 ≤ 2/Real.pi^2+3*h := by
    apply le_of_mul_le_mul_left _ hp2
    rw [mul_add,mul_div_cancel₀ _ hp2.ne']
    nlinarith only [hx.2,mul_le_mul_of_nonneg_right piBounds.1 hp.le]
  unfold B
  rw [abs_le,show (4:ℝ)/Real.pi^2 = 2*(2/Real.pi^2) by ring]
  constructor <;> linarith [yl]

lemma energy_numeric {h e : ℝ} (hp : 0 < h) (h1 : h ≤ 1)
    (ray : 6*e ≤ Real.pi^2*h^2)
    (loe : Real.pi^2*h^2*(1-2*e) ≤ (1+2*h)^2*(6*e)) :
    Real.pi^2*h^2 - (6*e) ≤ 224*h^3 := by
  have h2 : h^2 ≤ h := by nlinarith [h1]
  have he : Real.pi^2*h^2 ≤ 16*h^2 :=
    mul_le_mul_of_nonneg_right piBounds.2 (sq_nonneg h)
  have hu : (6*e) ≤ Real.pi^2*h^2 := ray
  have he' : 2*e ≤ 6*h := by linarith [ray]
  have hg : (1+2*h)^2 - 1 ≤ 8*h := by nlinarith
  have ht := mul_le_mul_of_nonneg_left hu (show 0 ≤ (1+2*h)^2 - 1 by nlinarith)
  have hq := mul_le_mul_of_nonneg_right (add_le_add he' hg)
    (show 0 ≤ Real.pi^2*h^2 by positivity)
  have hj := mul_le_mul_of_nonneg_left he hp.le
  nlinarith only [loe,ht,hq,hj]


/-- Quantified leading eigenvalue and endpoint coefficient from the actual kernel. -/
theorem height_coefficient {d : ℝ} (hd : 1 ≤ d) :
    ∃ (r : ℝ) (φ : ℝ → ℝ), Eigen d r φ ∧ (∀ x ∈ Icc 0 d, 0 < φ x) ∧ r < 1 ∧
      |(1-r)-Real.pi^2/(6*d^2)| ≤ 38/d^3 ∧ |vMode d φ-B| ≤ 6/d := by
  obtain ⟨r,φ,h,hp⟩ := mode_exists hd
  have hx := h.strict hp hd
  have h₁ := h.energy_upper hp hd
  have h₂ := h.energy_lower hp hd
  obtain ⟨y,hm,yl,yu⟩ := h.exit_moment hp hx
  have hd' := h.dp
  have he : 0 < 1/d := by positivity
  have he' : 1/d ≤ 1 := by rw [div_le_iff₀ hd'];linarith
  refine ⟨r,φ,h,hp,hx,?_,?_⟩
  · have h₃ := energy_numeric he he' h₁ h₂
    rw [abs_le,show Real.pi^2/(6*d^2) = Real.pi^2*(1/d)^2/6 by ring,
      show 38/d^3 = 38*(1/d)^3 by ring]
    constructor <;> linarith only [h₁,h₃,show 0 ≤ (1/d)^3 by positivity]
  · have hj := height_numeric he he' yl yu (exit_numeric he he' (sub_pos.mpr hx) h₁ h₂ hm)
    simpa only [mul_one_div] using hj

#print axioms height_coefficient
end
end Slit
