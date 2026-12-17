import Scale

set_option autoImplicit false
namespace Slit
noncomputable section

def windowCost (K L : ℝ) := K * (L + L^3 + L^5)
lemma windowCost_pos {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    0 < windowCost K L := by unfold windowCost; positivity

/-- Only require the two-term expansion on each fixed scale window.
The threshold 16 allows use of the odd cubic supersolution. -/
structure WindowData (F : ℝ → ℝ) (r c K : ℝ) : Prop where
  cpos : 0 < c
  Kpos : 0 < K
  narrow : ∀ d, 0 < d → d ≤ 1 → r^4 / 6 ≤ F d
  lower : ∀ d, 1 ≤ d → c * (r^4/d^2 + min (d^2) (r^4)) - K ≤ F d
  window : ∀ L d, 0 < L → 16*L ≤ r → 1 ≤ d → r ≤ L*d → d ≤ L*r →
    |F d - profile r d| ≤ windowCost K L*r

lemma locate_slit {F : ℝ → ℝ} {d r c K U L : ℝ}
    (h : WindowData F r c K) (hr : 1 ≤ r) (hL : 1 ≤ L) (hs : 6*U < r)
    (hLr : L < r) (hm : U+K ≤ c*L^2)
    (hd : 0 < d) (hval : F d ≤ U*r^2) :
    1 ≤ d ∧ r ≤ L*d ∧ d ≤ L*r := by
  have hrp : 0 < r := by linarith
  have hLp : 0 < L := by linarith
  have hr2 : r ≤ r^2 := by nlinarith
  have hd1 : 1 ≤ d := by
    by_contra! ht
    have hx := h.narrow d hd ht.le
    have hy := mul_lt_mul_of_pos_right (hs.trans_le hr2) (sq_pos_of_pos hrp)
    nlinarith
  have hz : r^4/d^2 + min (d^2) (r^4) ≤ (L*r)^2 := by
    apply le_of_mul_le_mul_left _ h.cpos
    calc
      _ ≤ F d + K := by linarith [h.lower d hd1]
      _ ≤ (U+K)*r^2 := by nlinarith [mul_le_mul_of_nonneg_left (hr.trans hr2) h.Kpos.le]
      _ ≤ (c*L^2)*r^2 := by gcongr
      _ = _ := by ring
  have h1 : r^4/d^2 ≤ (L*r)^2 :=
    (le_add_of_nonneg_right (le_min (sq_nonneg d) (by positivity))).trans hz
  have h2 : min (d^2) (r^4) ≤ (L*r)^2 :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ r^4/d^2)).trans hz
  refine ⟨hd1, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < d^2)] at h1
    have h3 : r^2 ≤ (L*d)^2 := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hrp)
      nlinarith
    nlinarith [mul_pos hLp hd]
  · rcases le_total (d^2) (r^4) with hj|hj
    · rw [min_eq_left hj] at h2
      nlinarith [mul_pos hLp hrp]
    · rw [min_eq_right hj] at h2
      have hm' : (L*r)^2 < (r*r)^2 := by gcongr
      nlinarith

lemma trial_slit {F : ℝ → ℝ} {r c K : ℝ} (h : WindowData F r c K)
    (hr : 1 ≤ r) (hκ : κ⁻¹ ≤ r) (hR : 16*W₀ ≤ r) :
    F (κ*r) ≤ floorVal r + windowCost K W₀ * r := by
  have hrp : 0 < r := by linarith
  have hk := κpos
  have hkd : 1 ≤ κ*r := by
    simpa [hk.ne'] using mul_le_mul_of_nonneg_left hκ hk.le
  have h₀ : r ≤ W₀*(κ*r) := by
    unfold W₀
    rw [add_mul, ← mul_assoc κ⁻¹ κ, inv_mul_cancel₀ hk.ne', one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have h₁ : κ*r ≤ W₀*r := by unfold W₀; rw [add_mul]; exact le_add_of_nonneg_right (by positivity)
  have hw := (abs_le.mp (h.window W₀ (κ*r) W₀pos hR hkd h₀ h₁)).2
  rw [profile_opt r hrp] at hw
  linarith

/-- Quantitative form of (1) and (2). The witnesses do not depend on the objective,
the number of steps, or the choice of a minimizing argument. -/
theorem optimize_slit {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∃ R P : ℝ, 0 < P ∧ ∀ r : ℝ, R ≤ r → ∀ F : ℝ → ℝ, WindowData F r c K →
      ∀ d : ℝ, 0 < d → (∀ x : ℝ, 0 < x → F d ≤ F x) →
      |d/r - κ| ≤ P / Real.sqrt r ∧ |F d - floorVal r| ≤ P*r := by
  have he := windowCost_pos hK W₀pos
  let U := 2 * Real.sqrt (A*B) + windowCost K W₀
  have hu : 0 < U := by unfold U; positivity
  let L := 1 + (U+K)/c
  have hl : 1 ≤ L := by unfold L; exact le_add_of_nonneg_right (by positivity)
  have hlp : 0 < L := by linarith
  have hmu : U+K ≤ c*L^2 := by
    calc
      U+K = c*(L-1) := by unfold L; field_simp; ring
      _ ≤ c*L^2 := by apply mul_le_mul_of_nonneg_left _ hc.le; nlinarith
  let J := windowCost K W₀ + windowCost K L
  have he' := windowCost_pos hK hlp
  have hj : 0 < J := add_pos he he'
  have hb := Bpos
  let P := J + Real.sqrt (J/B)
  have hp : 0 < P := by unfold P; positivity
  have hpj : J ≤ P := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  refine ⟨max (max (max 1 (κ⁻¹)) (max (6*U+1) (L+1))) (max (16*W₀) (16*L)), P, hp, ?_⟩
  intro r hr F h d hd hmin
  rcases max_le_iff.mp hr with ⟨hrb,hRc⟩
  obtain ⟨hrw,hrl⟩ := max_le_iff.mp hRc
  rcases max_le_iff.mp hrb with ⟨hfirst,hlast⟩
  rcases max_le_iff.mp hfirst with ⟨hr1, hrk⟩
  rcases max_le_iff.mp hlast with ⟨hu1,hl1⟩
  have hrp : 0 < r := by linarith
  have hv := (hmin (κ*r) (mul_pos κpos hrp)).trans (trial_slit h hr1 hrk hrw)
  have hv' : F d ≤ U*r^2 := by
    unfold U
    unfold floorVal at hv
    nlinarith [mul_le_mul_of_nonneg_left (show r ≤ r^2 by nlinarith) he.le]
  obtain ⟨hd1, hlo, hhi⟩ := locate_slit h hr1 hl (by linarith) (by linarith) hmu hd hv'
  have hw := (abs_le.mp (h.window L d hlp hrl hd1 hlo hhi)).1
  have hg := gap_lower r d hrp hd
  have hupp : B*(d-κ*r)^2 ≤ J*r := by unfold J; linarith
  constructor
  · have hsq : (d-κ*r)^2 ≤ (Real.sqrt (J/B)*Real.sqrt r)^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hrp.le, div_mul_eq_mul_div]
      rw [le_div_iff₀ hb]
      linarith
    have hdiff : |d-κ*r| ≤ Real.sqrt (J/B)*Real.sqrt r := by
      nlinarith [sq_abs (d-κ*r), show 0 ≤ Real.sqrt (J/B)*Real.sqrt r by positivity]
    have hgap : |d-κ*r| ≤ P * Real.sqrt r := hdiff.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hj.le) (Real.sqrt_nonneg _))
    rw [show d/r-κ=(d-κ*r)/r by field_simp, abs_div, abs_of_pos hrp]
    apply (div_le_div_of_nonneg_right hgap hrp.le).trans
    apply le_of_eq
    rw [div_eq_div_iff hrp.ne' (Real.sqrt_pos_of_pos hrp).ne', mul_assoc,
      ← sq, Real.sq_sqrt hrp.le]
  · have hpj' := mul_le_mul_of_nonneg_right hpj hrp.le
    have hbound := mul_nonneg hb.le (sq_nonneg (d-κ*r))
    have he₁ := mul_nonneg he.le hrp.le
    have he₂ := mul_nonneg he'.le hrp.le
    unfold J at hpj'
    rw [abs_le]
    constructor <;> linarith


#print axioms optimize_slit

end
end Slit
