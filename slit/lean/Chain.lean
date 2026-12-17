import Goal
import Azimuth

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Integrate over the free step u first, discarding every step leaving the slit. -/
lemma allowed_step {d x : ℝ} (hd : 0 < d) (hx : x ∈ Icc 0 d) (g : ℝ → ℝ) :
    (∫ u in (-1:ℝ)..1, (Icc 0 d).indicator g (x+u)) = ∫ y in lo x..hi d x, g y := by
  rw [intervalIntegral.integral_comp_add_left, ← sub_eq_add_neg,
    intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Icc, inter_comm, Icc_inter_Icc,
    intervalIntegral.integral_of_le (valid hd hx).1.le, ← integral_Icc_eq_integral_Ioc]
  rfl

/-- Cylinder parameters of the spherical area law. u is the vertical component. -/
def radius (u : ℝ) := Real.sqrt (1-u^2)

/-- Accumulate g of the final squared 3D displacement. Positions are in units
of one link. Normalization by the density of u is performed in eventMean. -/
def path3 (g : ℝ → ℝ) (d t : ℝ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, x, a, b => g (a^2+b^2+(x-t)^2)
  | n+1, x, a, b =>
    ∫ u in (-1:ℝ)..1, (Icc 0 d).indicator (fun y ↦
      (∫ θ in (0:ℝ)..2*Real.pi,
        path3 g d t n y (a+radius (y-x)*Real.cos θ) (b+radius (y-x)*Real.sin θ)) /
        (2*Real.pi)) (x+u)

/-- Integrate the initial uniform height as well as the N independent directions. -/
def eventMean (g : ℝ → ℝ) (n : ℕ) (d : ℝ) :=
  (∫ t in (0:ℝ)..d, path3 g d t n t 0 0) / (d*2^n)

/-- Conditional squared displacement with link length b and physical plate gap D. -/
def chain3D (b : ℝ) (n : ℕ) (D : ℝ) :=
  b^2 * (eventMean id n (D/b) / eventMean (fun _ ↦ 1) n (D/b))

lemma radius_sq {x y d : ℝ} (hy : y ∈ Icc (lo x) (hi d x)) :
    radius (y-x)^2 = 1-(y-x)^2 := by
  have h₁ : x-1 ≤ y := (le_max_right _ _).trans hy.1
  have h₂ : y ≤ x+1 := hy.2.trans (min_le_right _ _)
  exact Real.sq_sqrt (by nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)])

lemma path3_mass (n : ℕ) {d : ℝ} (hd : 0 < d) (t : ℝ) {x : ℝ} (hx : x ∈ Icc 0 d)
    (a b : ℝ) : path3 (fun _ ↦ 1) d t n x a b = mass n d x := by
  induction n generalizing x a b with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hw,ha,hb⟩ := valid hd hx
    rw [path3, allowed_step hd hx, mass]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hw.le]
    intro y hy
    have h : y ∈ Icc 0 d := ⟨ha.trans hy.1,hy.2.trans hb⟩
    dsimp only
    simp_rw [ih h]
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    field_simp

lemma path3_score (n : ℕ) {d : ℝ} (hd : 0 < d) (t : ℝ) {x : ℝ} (hx : x ∈ Icc 0 d)
    (a b : ℝ) : path3 id d t n x a b = score n d x t + (a^2+b^2)*mass n d x := by
  induction n generalizing x a b with
  | zero => simp [path3,score,mass,add_comm]
  | succ n ih =>
    obtain ⟨hw,ha,hb⟩ := valid hd hx
    have hs : Continuous (fun y ↦ score n d y t) :=
      (score_cont n).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    have hf : Continuous (fun y ↦ score n d y t + (1-(y-x)^2)*mass n d y) :=
      hs.add ((by fun_prop : Continuous (fun y : ℝ ↦ 1-(y-x)^2)).mul (mass_c n d))
    have hg : Continuous (fun y ↦ (a^2+b^2)*mass n d y) := continuous_const.mul (mass_c n d)
    rw [path3,allowed_step hd hx,score,mass,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hw.le]
    intro y hy
    have h : y ∈ Icc 0 d := ⟨ha.trans hy.1,hy.2.trans hb⟩
    dsimp only
    simp_rw [ih h]
    rw [angle_weighted,radius_sq hy]
    ring

theorem event_probability (n : ℕ) {d : ℝ} (hd : 0 < d) :
    eventMean (fun _ ↦ 1) n d = survival n d ∧ 0 < eventMean (fun _ ↦ 1) n d := by
  have h : eventMean (fun _ ↦ 1) n d = survival n d := by
    unfold eventMean survival denom
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hd.le]
    exact fun t ht ↦ path3_mass n hd t ht 0 0
  exact ⟨h,by rw [h]; exact div_pos (denom_pos n hd) (by positivity)⟩

theorem chain_equiv {b D : ℝ} (hb : 0 < b) (hD : 0 < D) (n : ℕ) :
    chain3D b n D = physical b n D := by
  have hd := div_pos hD hb
  have h : eventMean id n (D/b) = numer n (D/b) / ((D/b)*2^n) := by
    unfold eventMean numer
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hd.le]
    intro t ht
    simpa using path3_score n hd t ht 0 0
  rw [chain3D,h,(event_probability n hd).1,survival,physical,objective]
  have hp := denom_pos n hd
  field_simp

theorem conclusion_of_rates (h : Rates) : SlitConclusion chain3D := by
  let M := fun (b : ℝ) (n : ℕ) ↦
    {D : ℝ | 0 < D ∧ ∀ X : ℝ, 0 < X → chain3D b n D ≤ chain3D b n X}
  have hm : ∀ b : ℝ, 0 < b → ∀ n : ℕ, M b n = optimal b n := by
    intro b hb n
    ext D
    constructor
    · intro hD
      refine ⟨hD.1,fun X hX ↦ ?_⟩
      rw [← chain_equiv hb hD.1,← chain_equiv hb hX]
      exact hD.2 X hX
    · intro hD
      refine ⟨hD.1,fun X hX ↦ ?_⟩
      rw [chain_equiv hb hD.1,chain_equiv hb hX]
      exact hD.2 X hX
  constructor
  · intro b hb n hn
    change (M b n).Nonempty ∧ IsCompact (M b n)
    rw [hm b hb n]
    exact physical_attained hb n hn
  · obtain ⟨P,hP,hp⟩ := physical_rates h
    refine ⟨P,hP,?_⟩
    filter_upwards [hp] with n hn
    intro b hb D hD
    change D ∈ M b n at hD
    rw [hm b hb n] at hD
    rw [chain_equiv hb hD.1]
    exact hn b hb D hD

#print axioms chain_equiv
#print axioms event_probability
#print axioms conclusion_of_rates
end
end Slit
