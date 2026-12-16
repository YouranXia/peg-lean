import Model
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

def band := {p : ℝ × ℝ | |p.1-p.2| ≤ 1}
lemma band_mble : MeasurableSet band :=
  isClosed_le (by fun_prop : Continuous (fun p : ℝ × ℝ => |p.1-p.2|)) continuous_const
    |>.measurableSet

def Kpair (f g : ℝ → ℝ) (x y : ℝ) :=
  band.indicator (fun p => f p.1*g p.2) (x,y)

lemma slice {d x : ℝ} (hd : 0 < d) (hx : x ∈ Icc 0 d) (f g : ℝ → ℝ) :
    (∫ y in Icc 0 d, Kpair f g x y) = f x * ∫ y in lo x..hi d x, g y := by
  have hh : Kpair f g x = (Icc (x-1) (x+1)).indicator (fun y => f x*g y) := by
    funext y
    have he : (x,y) ∈ band ↔ y ∈ Icc (x-1) (x+1) := by
      change |x-y| ≤ 1 ↔ _
      rw [abs_le,mem_Icc]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    simp only [Kpair,indicator,he]
  rw [hh,setIntegral_indicator measurableSet_Icc,Icc_inter_Icc,
    intervalIntegral.integral_of_le (valid hd hx).1.le,← integral_Icc_eq_integral_Ioc,
    integral_const_mul]
  rfl

lemma symmetric {d : ℝ} (hd : 0 < d) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (0:ℝ)..d, f x * ∫ y in lo x..hi d x, g y) =
    ∫ y in (0:ℝ)..d, g y * ∫ x in lo y..hi d y, f x := by
  have h₁ : Integrable f (volume.restrict (Icc 0 d)) := hf.integrableOn_Icc
  have h₂ : Integrable g (volume.restrict (Icc 0 d)) := hg.integrableOn_Icc
  have hi : Integrable (Function.uncurry (Kpair f g))
      ((volume.restrict (Icc 0 d)).prod (volume.restrict (Icc 0 d))) :=
    (h₁.mul_prod h₂).indicator band_mble
  rw [intervalIntegral.integral_of_le hd.le,intervalIntegral.integral_of_le hd.le,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  apply Eq.trans _ ((integral_integral_swap hi).trans _)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact (slice hd hx f g).symm
  · apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    apply Eq.trans _ (slice hd hy g f)
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    have he : (x,y) ∈ band ↔ (y,x) ∈ band := by
      change |x-y| ≤ 1 ↔ |y-x| ≤ 1
      rw [abs_sub_comm]
    simp only [Kpair,indicator,mul_comm]
    split <;> split <;> first | rfl | tauto

lemma mass_pair {d : ℝ} (hd : 0 < d) (n m : ℕ) :
    (∫ x in (0:ℝ)..d, mass n d x * mass m d x) = denom (n+m) d := by
  induction n generalizing m with
  | zero => simp [mass,denom]
  | succ n ih =>
    simp only [mass]
    simp_rw [mul_comm (∫ y in _.._, mass n d y)]
    rw [symmetric hd (mass_c m d) (mass_c n d),show n+1+m = n+(m+1) by omega]
    exact ih (m+1)

lemma denom_zero (d : ℝ) : denom 0 d = d := by simp [denom,mass]

lemma denom_next {d : ℝ} (hd : 0 < d) (n : ℕ) :
    denom (n+1) d ≤ 2*denom n d := by
  rw [← mass_pair hd n 1,denom,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hd.le ((mass_c n d |>.mul (mass_c 1 d)).intervalIntegrable _ _)
    ((continuous_const.mul (mass_c n d)).intervalIntegrable _ _)
  intro x hx
  have h : mass 1 d x ≤ 2 := by
    simp only [mass,intervalIntegral.integral_const,smul_eq_mul,mul_one]
    linarith [show x-1 ≤ lo x from le_max_right _ _,show hi d x ≤ x+1 from min_le_right _ _]
  exact (mul_le_mul_of_nonneg_left h (mass_pos n hd hx).le).trans_eq (mul_comm _ _)

lemma gram {d : ℝ} (hd : 0 < d) (n m : ℕ) (a : ℝ) :
    0 ≤ denom (m+m) d - 2*a*denom (n+m) d + a^2*denom (n+n) d := by
  have hn : Continuous (fun x => mass n d x * mass n d x) := (mass_c n d).mul (mass_c n d)
  have hm : Continuous (fun x => mass m d x * mass m d x) := (mass_c m d).mul (mass_c m d)
  have hx : Continuous (fun x => 2*a*(mass n d x * mass m d x)) :=
    continuous_const.mul ((mass_c n d).mul (mass_c m d))
  have hy : Continuous (fun x => a^2*(mass n d x * mass n d x)) := continuous_const.mul hn
  rw [← mass_pair hd m m,← mass_pair hd n m,← mass_pair hd n n,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hm.intervalIntegrable _ _) (hx.intervalIntegrable _ _),
    ← intervalIntegral.integral_add ((show Continuous (fun x => mass m d x * mass m d x -
      2*a*(mass n d x * mass m d x)) from hm.sub hx).intervalIntegrable _ _) (hy.intervalIntegrable _ _)]
  apply intervalIntegral.integral_nonneg hd.le
  intro x _
  nlinarith only [sq_nonneg (mass m d x-a*mass n d x)]

def ratio (d : ℝ) (n : ℕ) := denom (2*(n+1)) d / denom (2*n) d

theorem ratio_mono {d : ℝ} (hd : 0 < d) : Monotone (ratio d) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := gram hd n (n+2) (ratio d n)
  rw [show n+2+(n+2) = 2*(n+1+1) by omega,show n+(n+2) = 2*(n+1) by omega,
    show n+n=2*n by omega] at h
  have h₀ := denom_pos (2*n) hd
  have h₁ := denom_pos (2*(n+1)) hd
  unfold ratio at *
  field_simp at h ⊢
  nlinarith only [h]

lemma concat_even {d : ℝ} (hd : 0 < d) (n k : ℕ) :
    denom (2*n) d * denom (2*k) d ≤ denom (2*(n+k)) d * d := by
  induction k with
  | zero => simp [denom_zero]
  | succ k ih =>
    have h := ratio_mono hd (show k ≤ n+k by omega)
    unfold ratio at h
    rw [div_le_div_iff₀ (denom_pos _ hd) (denom_pos _ hd)] at h
    rw [← Nat.add_assoc n k 1]
    apply le_of_mul_le_mul_right _ (denom_pos (2*k) hd)
    nlinarith only [mul_le_mul_of_nonneg_right ih (denom_pos (2*(k+1)) hd).le,
      mul_le_mul_of_nonneg_right h hd.le]

#print axioms symmetric
#print axioms concat_even
end
end Slit
