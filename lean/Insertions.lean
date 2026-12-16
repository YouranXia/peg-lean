import Symmetry
import Mathlib.Algebra.BigOperators.Intervals

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- A single weighted step and the accumulated excess in horizontal length. -/
def Wstep (d : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ y in lo x..hi d x, (1/3-(y-x)^2)*f y

def hScore : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | n+1, d, x => (∫ y in lo x..hi d x, hScore n d y) + Wstep d (mass n d) x

def entry (d : ℝ) (j k : ℕ) :=
  ∫ x in (0:ℝ)..d, mass j d x * Wstep d (mass k d) x

lemma Wstep_c (d : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (Wstep d f) := by
  let g := fun x y : ℝ => (1/3-(y-x)^2)*f y
  have hg : Continuous g.uncurry := by unfold g Function.uncurry;fun_prop
  have h₁ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ:=volume) (a₀:=0) hg (show Continuous (hi d) by unfold hi;fun_prop)
  have h₂ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ:=volume) (a₀:=0) hg (show Continuous lo by unfold lo;fun_prop)
  apply (h₁.sub h₂).congr
  intro x
  exact sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
    ((hg.uncurry_left x).intervalIntegrable 0 (lo x))
    ((hg.uncurry_left x).intervalIntegrable (lo x) (hi d x))).symm

lemma avg_c (d : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x => ∫ y in lo x..hi d x, f y) := by
  have h₁ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun (_ : ℝ) y => f y) (μ:=volume) (a₀:=0) (hf.comp continuous_snd)
    (show Continuous (hi d) by unfold hi;fun_prop)
  have h₂ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun (_ : ℝ) y => f y) (μ:=volume) (a₀:=0) (hf.comp continuous_snd)
    (show Continuous lo by unfold lo;fun_prop)
  apply (h₁.sub h₂).congr
  intro x
  exact sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 (lo x)) (hf.intervalIntegrable (lo x) (hi d x))).symm

lemma hScore_c (n : ℕ) (d : ℝ) : Continuous (hScore n d) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun x => (∫ y in lo x..hi d x, hScore n d y) + Wstep d (mass n d) x)
    exact (avg_c d ih).add (Wstep_c d (mass_c n d))

lemma score_split (n : ℕ) (d x t : ℝ) :
    score n d x t = endSq n d x t + (2*(n:ℝ)/3)*mass n d x + hScore n d x := by
  induction n generalizing x with
  | zero => simp [score,endSq,hScore]
  | succ n ih =>
    have hf := endSq_c n d t
    have hg : Continuous (fun y => (2*((n+1:ℕ):ℝ)/3)*mass n d y) :=
      continuous_const.mul (mass_c n d)
    have hw : Continuous (fun y => (1/3-(y-x)^2)*mass n d y) :=
      (by fun_prop : Continuous (fun y : ℝ => 1/3-(y-x)^2)).mul (mass_c n d)
    rw [score,endSq,mass,hScore,Wstep,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      ← intervalIntegral.integral_add ((hScore_c n d).intervalIntegrable _ _) (hw.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; exact hf.add hg)
        (by apply Continuous.intervalIntegrable; exact (hScore_c n d).add hw)]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [ih,Nat.cast_succ]
    ring

lemma hScore_sum {d : ℝ} (hd : 0 < d) (n l : ℕ) :
    (∫ x in (0:ℝ)..d, mass l d x*hScore n d x) =
      ∑ j ∈ Finset.range n, entry d (l+j) (n-1-j) := by
  induction n generalizing l with
  | zero => simp [hScore]
  | succ n ih =>
    simp only [hScore,mul_add]
    rw [intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; exact (mass_c l d).mul (avg_c d (hScore_c n d)))
      (by apply Continuous.intervalIntegrable; exact (mass_c l d).mul (Wstep_c d (mass_c n d))),
      symmetric hd (mass_c l d) (hScore_c n d)]
    have he : (∫ y in (0:ℝ)..d, hScore n d y * ∫ x in lo y..hi d y, mass l d x) =
        ∫ y in (0:ℝ)..d, mass (l+1) d y*hScore n d y := by
      apply intervalIntegral.integral_congr
      intro y _
      exact mul_comm _ _
    rw [he,ih,Finset.sum_range_succ']
    simp only [Nat.add_zero,Nat.add_sub_cancel,Nat.sub_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1 <;> omega

theorem horizontal_identity {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (objective n d - 2*(n:ℝ)/3 - vertical n d)*denom n d =
      ∑ j ∈ Finset.range n, entry d j (n-1-j) := by
  have hf := endSq_diag n d
  have hg : Continuous (fun x => (2*(n:ℝ)/3)*mass n d x) := continuous_const.mul (mass_c n d)
  have he : numer n d = (∫ x in (0:ℝ)..d, endSq n d x x) +
      (2*(n:ℝ)/3)*denom n d + ∫ x in (0:ℝ)..d, hScore n d x := by
    unfold numer denom
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; exact hf.add hg)
        ((hScore_c n d).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x _
    exact score_split n d x x
  have hs := hScore_sum hd n 0
  simp only [mass,one_mul,zero_add] at hs
  unfold objective vertical
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ (denom_pos _ hd).ne',
    div_mul_cancel₀ _ (denom_pos _ hd).ne',he,hs]
  ring

#print axioms horizontal_identity
end
end Slit
