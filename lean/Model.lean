import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/- Height integral. The common factor 1/(d*2^n) cancels in the quotient.
The horizontal azimuth has already been integrated out. -/
def lo (x : ℝ) := max 0 (x - 1)
def hi (d x : ℝ) := min d (x + 1)

def mass : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | n+1, d, x => ∫ y in lo x..hi d x, mass n d y

/-- Terminal height relative to t, plus all horizontal squared increments. -/
def score : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, x, t => (x-t)^2
  | n+1, d, x, t => ∫ y in lo x..hi d x,
      score n d y t + (1 - (y-x)^2) * mass n d y

def denom (n : ℕ) (d : ℝ) := ∫ x in (0:ℝ)..d, mass n d x
def numer (n : ℕ) (d : ℝ) := ∫ x in (0:ℝ)..d, score n d x x
def objective (n : ℕ) (d : ℝ) := numer n d / denom n d

private lemma int_move {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {f : X → ℝ → ℝ} {a b : X → ℝ}
    (hf : Continuous f.uncurry) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => ∫ y in a x..b x, f x y) := by
  have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hf hb
  have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hf ha
  apply (h1.sub h2).congr
  intro x
  have hi' : ∀ y z : ℝ, IntervalIntegrable (f x) volume y z :=
    (hf.uncurry_left x).intervalIntegrable
  exact sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
    (hi' 0 (a x)) (hi' (a x) (b x))).symm

lemma mass_cont (n : ℕ) : Continuous (fun z : ℝ × ℝ => mass n z.1 z.2) := by
  induction n with
  | zero => simp only [mass]; exact continuous_const
  | succ n ih =>
    simp only [mass]
    apply int_move
    · exact ih.comp (show Continuous (fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.2)) by fun_prop)
    · unfold lo; fun_prop
    · unfold hi; fun_prop

lemma score_cont (n : ℕ) : Continuous (fun z : ℝ × ℝ × ℝ => score n z.1 z.2.1 z.2.2) := by
  induction n with
  | zero => simp only [score]; fun_prop
  | succ n ih =>
    simp only [score]
    apply int_move
    · unfold Function.uncurry
      apply Continuous.add
      · exact ih.comp (show Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ =>
          (z.1.1,z.2,z.1.2.2)) by fun_prop)
      · apply Continuous.mul
        · fun_prop
        · exact (mass_cont n).comp (show Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ =>
            (z.1.1,z.2)) by fun_prop)
    · unfold lo; fun_prop
    · unfold hi; fun_prop

lemma mass_c (n : ℕ) (d : ℝ) : Continuous (mass n d) :=
  (mass_cont n).comp (continuous_const.prodMk continuous_id)

lemma score_c (n : ℕ) (d : ℝ) : Continuous (fun x => score n d x x) :=
  (score_cont n).comp (continuous_const.prodMk (continuous_id.prodMk continuous_id))

lemma valid {d x : ℝ} (hd : 0 < d) (hx : x ∈ Icc 0 d) :
    lo x < hi d x ∧ 0 ≤ lo x ∧ hi d x ≤ d := by
  obtain ⟨hx0,hxd⟩ := hx
  unfold lo hi
  exact ⟨max_lt (lt_min hd (by linarith)) (lt_min (by linarith) (by linarith)),
    le_max_left _ _, min_le_left _ _⟩

lemma mass_pos (n : ℕ) {d x : ℝ} (hd : 0 < d) (hx : x ∈ Icc 0 d) : 0 < mass n d x := by
  induction n generalizing x with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass]
    obtain ⟨hw,ha,hb⟩ := valid hd hx
    exact intervalIntegral.integral_pos hw (mass_c n d).continuousOn
      (fun y hy => (ih ⟨ha.trans hy.1.le, hy.2.trans hb⟩).le)
      ⟨lo x, ⟨le_rfl,hw.le⟩, ih ⟨ha,hw.le.trans hb⟩⟩

lemma denom_pos (n : ℕ) {d : ℝ} (hd : 0 < d) : 0 < denom n d :=
  intervalIntegral.integral_pos hd (mass_c n d).continuousOn
    (fun _ hy => (mass_pos n hd ⟨hy.1.le,hy.2⟩).le)
    ⟨0,left_mem_Icc.mpr hd.le,mass_pos n hd (left_mem_Icc.mpr hd.le)⟩

lemma objective_cont (n : ℕ) : ContinuousOn (objective n) (Ioi 0) := by
  have hnum : Continuous (numer n) := by
    unfold numer
    apply int_move _ continuous_const continuous_id
    exact (score_cont n).comp (show Continuous (fun z : ℝ × ℝ => (z.1,z.2,z.2)) by fun_prop)
  have hden : Continuous (denom n) := by
    unfold denom
    exact int_move (f := fun d y => mass n d y) (mass_cont n) continuous_const continuous_id
  exact hnum.continuousOn.div hden.continuousOn (fun d hd => (denom_pos n hd).ne')

private lemma int_poly (a b u v w : ℝ) :
    (∫ y in a..b, u*y^2 + v*y + w) =
    u*((b^3-a^3)/3) + v*((b^2-a^2)/2) + (b-a)*w := by
  rw [intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const,
    intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, integral_pow, integral_id]
  norm_num

private lemma narrow_bounds {d x : ℝ} (hd : d ≤ 1) (hx : x ∈ Icc 0 d) :
    lo x = 0 ∧ hi d x = d := by
  obtain ⟨hx0,hxd⟩ := hx
  exact ⟨max_eq_left (by linarith), min_eq_left (by linarith)⟩

lemma mass_narrow (n : ℕ) {d x : ℝ} (hd : d ≤ 1) (hx : x ∈ Icc 0 d) :
    mass n d x = d^n := by
  induction n generalizing x with
  | zero => simp [mass]
  | succ n ih =>
    obtain ⟨ha,hb⟩ := narrow_bounds hd hx
    rw [mass, ha, hb]
    have h0 : 0 ≤ d := hx.1.trans hx.2
    calc
      _ = ∫ _ in (0:ℝ)..d, d^n := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le h0]
        exact fun y hy => ih hy
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

lemma score_narrow (n : ℕ) {d x : ℝ} (t : ℝ) (hd : d ≤ 1) (hx : x ∈ Icc 0 d) :
    score (n+1) d x t = d^(n+1) *
      ((n:ℝ)+1-n*d^2/6+t^2-t*d-x^2+x*d) := by
  have h0 : 0 ≤ d := hx.1.trans hx.2
  induction n generalizing x with
  | zero =>
    obtain ⟨ha,hb⟩ := narrow_bounds hd hx
    rw [score, ha, hb]
    calc
      _ = ∫ y in (0:ℝ)..d, (0:ℝ)*y^2 + (2*x-2*t)*y + (1+t^2-x^2) := by
        apply intervalIntegral.integral_congr
        intro y _
        simp only [score, mass]
        ring
      _ = _ := by rw [int_poly]; push_cast; ring
  | succ n ih =>
    obtain ⟨ha,hb⟩ := narrow_bounds hd hx
    rw [score, ha, hb]
    calc
      _ = ∫ y in (0:ℝ)..d, (-2*d^(n+1))*y^2 + (d^(n+1)*(d+2*x))*y +
          d^(n+1)*((n:ℝ)+2-n*d^2/6+t^2-t*d-x^2) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le h0]
        intro y hy
        dsimp only
        rw [ih hy, mass_narrow _ hd hy]
        ring
      _ = _ := by rw [int_poly]; push_cast; ring

theorem objective_narrow (n : ℕ) {d : ℝ} (h0 : 0 < d) (hd : d ≤ 1) :
    objective (n+1) d = (n:ℝ)+1-n*d^2/6 := by
  rw [objective, div_eq_iff (denom_pos _ h0).ne']
  unfold numer denom
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h0.le]
  intro x hx
  dsimp only
  rw [score_narrow _ _ hd hx, mass_narrow _ hd hx]
  ring

#print axioms objective_narrow

/-- Unnormalized terminal squared displacement. -/
def endSq : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, x, t => (x-t)^2
  | n+1, d, x, t => ∫ y in lo x..hi d x, endSq n d y t

def vertical (n : ℕ) (d : ℝ) :=
  (∫ x in (0:ℝ)..d, endSq n d x x) / denom n d

def survival (n : ℕ) (d : ℝ) := denom n d / (d*2^n)

lemma endSq_cont (n : ℕ) (d : ℝ) : Continuous (fun z : ℝ × ℝ => endSq n d z.1 z.2) := by
  induction n with
  | zero => simp only [endSq]; fun_prop
  | succ n ih =>
    simp only [endSq]
    apply int_move
    · exact ih.comp (show Continuous (fun z : (ℝ × ℝ) × ℝ => (z.2,z.1.2)) by fun_prop)
    · unfold lo; fun_prop
    · unfold hi; fun_prop

lemma endSq_c (n : ℕ) (d t : ℝ) : Continuous (fun y => endSq n d y t) :=
  (endSq_cont n d).comp (continuous_id.prodMk continuous_const)
lemma endSq_diag (n : ℕ) (d : ℝ) : Continuous (fun y => endSq n d y y) :=
  (endSq_cont n d).comp (continuous_id.prodMk continuous_id)
end
end Slit
