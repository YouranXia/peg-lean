import Insertions

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

def evolve (d : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => fun x => ∫ y in lo x..hi d x, evolve d f n y

def mid (d x : ℝ) := x-d/2
def moment2 (d : ℝ) (n : ℕ) :=
  ∫ x in (0:ℝ)..d, (mid d x)^2 * mass n d x
def cross (d : ℝ) (n : ℕ) :=
  ∫ x in (0:ℝ)..d, mid d x * evolve d (mid d) n x

lemma evolve_c (d : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) : Continuous (evolve d f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact avg_c d ih

lemma reversal {d : ℝ} (hd : 0 < d) {f : ℝ → ℝ} (hf : Continuous f) (n l : ℕ) :
    (∫ x in (0:ℝ)..d, mass l d x * evolve d f n x) =
    ∫ x in (0:ℝ)..d, f x * mass (n+l) d x := by
  induction n generalizing l with
  | zero =>
    simp only [evolve,zero_add]
    apply intervalIntegral.integral_congr
    intro x _
    exact mul_comm _ _
  | succ n ih =>
    simp only [evolve]
    rw [symmetric hd (mass_c l d) (evolve_c d hf n),show n+1+l = n+(l+1) by omega,
      ← ih (l+1)]
    apply intervalIntegral.integral_congr
    intro x _
    exact mul_comm _ _

lemma mid_c (d : ℝ) : Continuous (mid d) := by unfold mid;fun_prop
lemma mid2_c (d : ℝ) : Continuous (fun x => (mid d x)^2) := (mid_c d).pow 2

lemma end_decomp (n : ℕ) (d t x : ℝ) :
    endSq n d x t = evolve d (fun y => (mid d y)^2) n x +
      (mid d t)^2*mass n d x - (2*mid d t)*evolve d (mid d) n x := by
  induction n generalizing x with
  | zero => simp only [endSq,evolve,mass,mid];ring
  | succ n ih =>
    have hf := evolve_c d (mid2_c d) n
    have hg : Continuous (fun y => (mid d t)^2*mass n d y) := continuous_const.mul (mass_c _ d)
    have hw : Continuous (fun y => (2*mid d t)*evolve d (mid d) n y) :=
      continuous_const.mul (evolve_c d (mid_c d) n)
    rw [endSq,evolve,mass,evolve,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; exact hf.add hg)
        (hw.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro y _
    exact ih y

theorem vertical_identity {d : ℝ} (hd : 0 < d) (n : ℕ) :
    vertical n d * denom n d = 2*(moment2 d n - cross d n) := by
  have hr := reversal hd (mid2_c d) n 0
  simp only [mass,one_mul,add_zero] at hr
  have hf := evolve_c d (mid2_c d) n
  have hg : Continuous (fun y => (mid d y)^2*mass n d y) := (mid2_c d).mul (mass_c _ d)
  have hw : Continuous (fun y => 2*(mid d y * evolve d (mid d) n y)) :=
    continuous_const.mul ((mid_c d).mul (evolve_c d (mid_c d) n))
  rw [vertical,div_mul_cancel₀ _ (denom_pos _ hd).ne']
  calc
    _ = (∫ x in (0:ℝ)..d, evolve d (fun y => (mid d y)^2) n x) +
          moment2 d n - 2*cross d n := by
      unfold moment2 cross
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
        ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; exact hf.add hg)
          (hw.intervalIntegrable _ _)]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [end_decomp,mul_assoc]
    _ = _ := by unfold moment2;rw [hr];ring

#print axioms vertical_identity
end
end Slit
