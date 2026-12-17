import Model

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/- A direct, non-Fourier small-ball bound. The rational majorant s/(s+x²)
broadens by 16 per step. Its amplitude loses a definite power of the width. -/
def bump (s x : ℝ) := s/(s+x^2)
def damp (s : ℝ) := (8*s+127)/(8*(s+16))
def spread (s : ℝ) (n : ℕ) := s+16*(n:ℝ)
def amp (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => amp s n * damp (spread s n)

lemma spread_succ (s : ℝ) (n : ℕ) : spread s (n+1) = spread s n + 16 := by
  unfold spread; push_cast; ring

lemma spread_ge {s : ℝ} (hs : 16 ≤ s) (n : ℕ) : 16 ≤ spread s n :=
  hs.trans (le_add_of_nonneg_right (by positivity))

lemma amp_pos {s : ℝ} (hs : 16 ≤ s) (n : ℕ) : 0 < amp s n := by
  induction n with
  | zero => simp [amp]
  | succ n ih =>
    have hw : 0 < spread s n := by linarith [spread_ge hs n]
    rw [amp]
    unfold damp
    positivity

lemma damp_bound {s : ℝ} (hs : 16 ≤ s) : damp s ^ 256 * (s+16) ≤ s := by
  have hp : 0 < s := by linarith
  have hd : 0 < damp s := by unfold damp; positivity
  have h₁ : 1 + 1/(8*s+127) = (damp s)⁻¹ := by unfold damp; field_simp; ring
  have h₂ := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(8*s+127) by
    linarith [show (0:ℝ) ≤ 1/(8*s+127) by positivity]) 256
  rw [h₁, inv_pow] at h₂
  have h₃ : (s+16)/s ≤ 1 + (↑(256:ℕ):ℝ)*(1/(8*s+127)) := by
    push_cast
    field_simp
    linarith
  have h₄ := h₃.trans h₂
  rw [le_inv_comm₀ (by positivity) (by positivity), inv_div] at h₄
  exact (le_div_iff₀ (by positivity : 0 < s+16)).mp h₄

lemma amp_bound {s : ℝ} (hs : 16 ≤ s) (n : ℕ) :
    amp s n ^ 256 * spread s n ≤ s := by
  induction n with
  | zero => simp [spread,amp]
  | succ n ih =>
    rw [amp,spread_succ,mul_pow,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (damp_bound (spread_ge hs n)) (by positivity)).trans ih

def quad (s x u : ℝ) :=
  s*((s+x^2)^2-2*x*u*(s+x^2)+(-s+15*x^2+4)*u^2)/(s+x^2)^3

lemma bump_majorant {s x u : ℝ} (hs : 16 ≤ s) (hu : u^2 ≤ 1) :
    bump s (x+u) ≤ quad s x u := by
  have hp : 0 < s := by linarith
  have h₁ : s+x^2 ≤ 2*(s+(x+u)^2) := by nlinarith [sq_nonneg (x+2*u)]
  have h₂ : (2*x+u)^2 ≤ 8*x^2+2 := by nlinarith [sq_nonneg (2*x-u)]
  have h₃ : (2*x+u)^2*(s+x^2) ≤ (16*x^2+4)*(s+(x+u)^2) := by
    apply (mul_le_mul h₂ h₁ (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  unfold bump quad
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ s*u^2 by positivity)]

lemma bump_mean {s : ℝ} (hs : 16 ≤ s) (x : ℝ) :
    s*((s+x^2)^2+(-s+15*x^2+4)/3)/(s+x^2)^3 ≤ damp s * bump (s+16) x := by
  have hp : 0 < s := by linarith
  have h₁ : 0 ≤ s*(96*s-512) := mul_nonneg hp.le (by linarith)
  have h₂ : 0 ≤ s*x^2*(263*s-1952) := mul_nonneg (by positivity) (by linarith)
  unfold damp bump
  field_simp
  nlinarith only [h₁,h₂,show 0 ≤ s^3 by positivity,show 0 ≤ s*x^4 by positivity,
    show 0 ≤ x^6 by positivity]

lemma shiftQuad (x a b c : ℝ) :
    (∫ y in x-1..x+1, a*(y-x)^2 + b*(y-x) + c) = 2*(a/3+c) := by
  calc
    _ = ∫ y in x-1..x+1, a*y^2 + (b-2*a*x)*y + (a*x^2-b*x+c) := by
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add
        (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const,
        intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const,smul_eq_mul,integral_pow,integral_id]
      norm_num
      ring

lemma bump_cont {s : ℝ} (hs : 16 ≤ s) : Continuous (bump s) := by
  have hp : 0 < s := by linarith
  unfold bump
  exact continuous_const.div (by fun_prop) (by intro x; positivity)

lemma smoothing {s : ℝ} (hs : 16 ≤ s) (x t : ℝ) :
    (∫ y in x-1..x+1, bump s (y-t)) ≤ 2*(damp s * bump (s+16) (x-t)) := by
  have hp : 0 < s := by linarith
  set z := x-t
  let a := s*(-s+15*z^2+4)/(s+z^2)^3
  let b := -2*z*s/(s+z^2)^2
  let c := s/(s+z^2)
  apply le_trans _ (mul_le_mul_of_nonneg_left (bump_mean hs z) (by norm_num : (0:ℝ) ≤ 2))
  rw [show s*((s+z^2)^2+(-s+15*z^2+4)/3)/(s+z^2)^3 = a/3+c by
    unfold a c; field_simp; ring,← shiftQuad x a b c]
  have hf : Continuous (fun y => bump s (y-t)) := (bump_cont hs).comp (by fun_prop)
  apply intervalIntegral.integral_mono_on (by linarith) (hf.intervalIntegrable _ _)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro y hy
  have hu : (y-x)^2 ≤ 1 :=
    by nlinarith only [mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)]
  rw [show y-t=z+(y-x) by unfold z;ring]
  apply (bump_majorant hs hu).trans
  unfold quad a b c
  exact le_of_eq (by field_simp; ring)

#print axioms smoothing
#print axioms amp_bound
end
end Slit
