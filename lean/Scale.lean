import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace Slit
noncomputable section

def A : ℝ := 2 * Real.pi ^ 2 / 45
def B : ℝ := 1/2 - 4 / Real.pi ^ 2
def κ : ℝ := Real.sqrt (Real.sqrt (A/B))

lemma Apos : 0 < A := by unfold A; positivity
lemma Bpos : 0 < B := by
  unfold B
  have h : (8:ℝ) < Real.pi^2 := by nlinarith [Real.pi_gt_three]
  rw [sub_pos, div_lt_iff₀ (by positivity : 0 < Real.pi ^ 2)]
  linarith

lemma κpos : 0 < κ := by
  have := Apos
  have := Bpos
  unfold κ
  positivity

lemma Bκ4 : B * κ^4 = A := by
  have h := Bpos
  have ha := Apos
  unfold κ
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]
  field_simp

lemma Bκ2 : B * κ^2 = Real.sqrt (A*B) := by
  have hb := Bpos
  have ha := Apos
  have h : (B * κ^2)^2 = A * B := by
    calc
      _ = B * κ^4 * B := by ring
      _ = _ := by rw [Bκ4]
  rw [← h, Real.sqrt_sq (by positivity)]

/-- r is the fourth root of the segment count. All lengths are in units of b. -/
def profile (r d : ℝ) := A * (r^4 / d^2) + B*d^2
def floorVal (r : ℝ) := 2 * Real.sqrt (A*B) * r^2

lemma gap_identity (r d : ℝ) (hd : 0 < d) :
    profile r d - floorVal r = B * ((d^2 - κ^2*r^2)/d)^2 := by
  unfold profile floorVal
  rw [← Bκ2, ← Bκ4]
  field_simp
  ring

lemma gap_lower (r d : ℝ) (hr : 0 < r) (hd : 0 < d) :
    B*(d-κ*r)^2 ≤ profile r d - floorVal r := by
  have hk := κpos
  rw [gap_identity r d hd]
  apply mul_le_mul_of_nonneg_left _ Bpos.le
  rw [show (d^2-κ^2*r^2)/d = (d-κ*r) * ((d+κ*r)/d) by field_simp; ring, mul_pow]
  have h : 1 ≤ (d+κ*r)/d := by rw [le_div_iff₀ hd]; nlinarith
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h)

lemma profile_opt (r : ℝ) (hr : 0 < r) : profile r (κ*r) = floorVal r := by
  apply sub_eq_zero.mp
  rw [gap_identity _ _ (mul_pos κpos hr), mul_pow, sub_self, zero_div]
  ring

/-- Dominating the exponential error by a rational function. -/
lemma tail (r d c : ℝ) (hr : 0 < r) (hd : 0 < d) (hc : 0 < c) :
    d^2 * Real.exp (-c*r^4/d^2) ≤ d^4/(c*r^4) := by
  have he : c*r^4/d^2 ≤ Real.exp (c*r^4/d^2) :=
    le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  rw [neg_mul, neg_div, Real.exp_neg, ← div_eq_mul_inv]
  apply le_trans (div_le_div_of_nonneg_left (sq_nonneg d) (by positivity) he)
  exact le_of_eq (by field_simp)

structure Bounds (F : ℝ → ℝ) (r c K : ℝ) : Prop where
  cpos : 0 < c
  Kpos : 0 < K
  narrow : ∀ d, 0 < d → d ≤ 1 → r^4 / 6 ≤ F d
  lower : ∀ d, 1 ≤ d → c * (r^4/d^2 + min (d^2) (r^4)) - K ≤ F d
  expand : ∀ d, 1 ≤ d → |F d - profile r d| ≤
    K * (1 + r^4/d^3 + d + d^2 * Real.exp (-c*r^4/d^2))

def err (c K L : ℝ) := K * (1 + L^3 + L + L^4/c)

lemma err_pos {c K L : ℝ} (hc : 0 < c) (hK : 0 < K) (hL : 0 < L) :
    0 < err c K L := by unfold err; positivity

/-- The expansion on a fixed window, (21) before division by r². -/
theorem window {F : ℝ → ℝ} {r c K L d : ℝ} (h : Bounds F r c K)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hlo : r ≤ L*d) (hhi : d ≤ L*r) (hL : 0 < L) :
    |F d - profile r d| ≤ err c K L * r := by
  have hdp : 0 < d := by linarith
  have hrp : 0 < r := by linarith
  have hc := h.cpos
  have h₁ : r^4 / d^3 ≤ L^3 * r := by
    rw [div_le_iff₀ (by positivity : 0 < d^3)]
    calc
      r^4 = r^3 * r := by ring
      _ ≤ (L*d)^3 * r := by gcongr
      _ = _ := by ring
  have h₂ : d^2 * Real.exp (-c*r^4/d^2) ≤ L^4/c * r := by
    apply (tail r d c hrp hdp hc).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ L^4/c) hr)
    rw [div_le_iff₀ (by positivity : 0 < c*r^4)]
    calc
      d^4 ≤ (L*r)^4 := by gcongr
      _ = _ := by field_simp
  apply (h.expand d hd).trans
  unfold err
  rw [mul_assoc K]
  apply mul_le_mul_of_nonneg_left _ h.Kpos.le
  linarith

/-- A trial bound plus coercivity forces every minimizer into one window. -/
lemma localize {F : ℝ → ℝ} {d r c K U L : ℝ}
    (h : Bounds F r c K) (hr : 1 ≤ r) (hL : 1 ≤ L) (hs : 6*U < r)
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

def W₀ := κ + κ⁻¹
lemma W₀pos : 0 < W₀ := by have := κpos; unfold W₀; positivity

lemma trial {F : ℝ → ℝ} {r c K : ℝ} (h : Bounds F r c K)
    (hr : 1 ≤ r) (hκ : κ⁻¹ ≤ r) :
    F (κ*r) ≤ floorVal r + err c K W₀ * r := by
  have hrp : 0 < r := by linarith
  have hk := κpos
  have hkd : 1 ≤ κ*r := by
    simpa [hk.ne'] using mul_le_mul_of_nonneg_left hκ hk.le
  have h₀ : r ≤ W₀*(κ*r) := by
    unfold W₀
    rw [add_mul, ← mul_assoc κ⁻¹ κ, inv_mul_cancel₀ hk.ne', one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have h₁ : κ*r ≤ W₀*r := by unfold W₀; rw [add_mul]; exact le_add_of_nonneg_right (by positivity)
  have hw := (abs_le.mp (window h hr hkd h₀ h₁ W₀pos)).2
  rw [profile_opt r hrp] at hw
  linarith

/-- Quantitative form of (1) and (2). The witnesses do not depend on the objective,
the number of steps, or the choice of a minimizing argument. -/
theorem optimize {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∃ R P : ℝ, 0 < P ∧ ∀ r : ℝ, R ≤ r → ∀ F : ℝ → ℝ, Bounds F r c K →
      ∀ d : ℝ, 0 < d → (∀ x : ℝ, 0 < x → F d ≤ F x) →
      |d/r - κ| ≤ P / Real.sqrt r ∧ |F d - floorVal r| ≤ P*r := by
  have he := err_pos hc hK W₀pos
  let U := 2 * Real.sqrt (A*B) + err c K W₀
  have hu : 0 < U := by unfold U; positivity
  let L := 1 + (U+K)/c
  have hl : 1 ≤ L := by unfold L; exact le_add_of_nonneg_right (by positivity)
  have hlp : 0 < L := by linarith
  have hmu : U+K ≤ c*L^2 := by
    calc
      U+K = c*(L-1) := by unfold L; field_simp; ring
      _ ≤ c*L^2 := by apply mul_le_mul_of_nonneg_left _ hc.le; nlinarith
  let J := err c K W₀ + err c K L
  have he' := err_pos hc hK hlp
  have hj : 0 < J := add_pos he he'
  have hb := Bpos
  let P := J + Real.sqrt (J/B)
  have hp : 0 < P := by unfold P; positivity
  have hpj : J ≤ P := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  refine ⟨max (max 1 (κ⁻¹)) (max (6*U+1) (L+1)), P, hp, ?_⟩
  intro r hr F h d hd hmin
  rcases max_le_iff.mp hr with ⟨hfirst,hlast⟩
  rcases max_le_iff.mp hfirst with ⟨hr1, hrk⟩
  rcases max_le_iff.mp hlast with ⟨hu1,hl1⟩
  have hrp : 0 < r := by linarith
  have hv := (hmin (κ*r) (mul_pos κpos hrp)).trans (trial h hr1 hrk)
  have hv' : F d ≤ U*r^2 := by
    unfold U
    unfold floorVal at hv
    nlinarith [mul_le_mul_of_nonneg_left (show r ≤ r^2 by nlinarith) he.le]
  obtain ⟨hd1, hlo, hhi⟩ := localize h hr1 hl (by linarith) (by linarith) hmu hd hv'
  have hw := (abs_le.mp (window h hr1 hd1 hlo hhi hlp)).1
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

#print axioms optimize
end
end Slit
