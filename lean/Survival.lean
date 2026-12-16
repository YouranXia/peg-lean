import Smoothing
import Symmetry

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

def barrier (n : ℕ) (d x : ℝ) := d^2 - 4*(x-d/2)^2 - 4*(n:ℝ)/3

lemma free_barrier (n : ℕ) (d x : ℝ) :
    (∫ y in x-1..x+1, barrier n d y) = 2*barrier (n+1) d x := by
  calc
    _ = ∫ y in x-1..x+1, (-4)*(y-x)^2 + (4*d-8*x)*(y-x) + barrier n d x := by
      apply intervalIntegral.integral_congr
      intro y _
      unfold barrier
      dsimp only
      ring
    _ = _ := by rw [shiftQuad]; unfold barrier; push_cast; ring

lemma int_nonpos {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ∀ y ∈ Icc a b, f y ≤ 0) :
    (∫ y in a..b, f y) ≤ 0 := by
  have h := intervalIntegral.integral_nonneg (μ:=volume) hab (f:=fun y => -f y)
    (fun y hy => neg_nonneg.mpr (hf y hy))
  rwa [intervalIntegral.integral_neg,neg_nonneg] at h

lemma truncate_barrier (n : ℕ) {d x : ℝ} (hd : 0 < d) :
    2*barrier (n+1) d x ≤ ∫ y in lo x..hi d x, barrier n d y := by
  have hi' : ∀ a b, IntervalIntegrable (barrier n d) volume a b :=
    (show Continuous (barrier n d) by unfold barrier; fun_prop).intervalIntegrable
  have hl : (∫ y in x-1..lo x, barrier n d y) ≤ 0 := by
    by_cases h : 0 ≤ x-1
    · rw [lo,max_eq_right h,intervalIntegral.integral_same]
    · rw [lo,max_eq_left (le_of_not_ge h)]
      apply int_nonpos (le_of_not_ge h)
      intro y hy
      unfold barrier
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le hy.2,Nat.cast_nonneg (α:=ℝ) n]
  have hr : (∫ y in hi d x..x+1, barrier n d y) ≤ 0 := by
    by_cases h : x+1 ≤ d
    · rw [hi,min_eq_right h,intervalIntegral.integral_same]
    · rw [hi,min_eq_left (le_of_not_ge h)]
      apply int_nonpos (le_of_not_ge h)
      intro y hy
      unfold barrier
      nlinarith [mul_nonneg (hd.le.trans hy.1) (sub_nonneg.mpr hy.1),Nat.cast_nonneg (α:=ℝ) n]
  rw [← free_barrier,← intervalIntegral.integral_add_adjacent_intervals
    (hi' (x-1) (lo x)) (hi' (lo x) (x+1)),← intervalIntegral.integral_add_adjacent_intervals
    (hi' (lo x) (hi d x)) (hi' (hi d x) (x+1))]
  linarith

lemma mass_barrier (n : ℕ) {d x : ℝ} (hd : 0 < d) (hx : x ∈ Icc 0 d) :
    (2:ℝ)^n*barrier n d x ≤ d^2*mass n d x := by
  induction n generalizing x with
  | zero =>
    simp only [mass,barrier,pow_zero,Nat.cast_zero]
    nlinarith [sq_nonneg (x-d/2)]
  | succ n ih =>
    obtain ⟨hw,ha,hb⟩ := valid hd hx
    rw [pow_succ,mul_assoc,mass]
    apply (mul_le_mul_of_nonneg_left (truncate_barrier n (x:=x) hd) (by positivity)).trans
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hw.le
      (by apply Continuous.intervalIntegrable; unfold barrier;fun_prop)
      ((continuous_const.mul (mass_c n d)).intervalIntegrable _ _)
    intro y hy
    exact ih ⟨ha.trans hy.1,hy.2.trans hb⟩

lemma short_survival (n : ℕ) {d : ℝ} (hd : 0 < d) (hk : 8*(n:ℝ) ≤ d^2) :
    d*2^n/4 ≤ denom n d := by
  have hw : d/4 ≤ 3*d/4 := by linarith
  have hl : (∫ x in d/4..3*d/4, mass n d x) ≤ denom n d := by
    apply intervalIntegral.integral_mono_interval (by linarith) hw (by linarith) _
      ((mass_c n d).intervalIntegrable _ _)
    exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx => (mass_pos n hd ⟨hx.1.le,hx.2⟩).le
  apply le_trans _ hl
  calc
    _ = ∫ _ in d/4..3*d/4, (2:ℝ)^n/2 := by
      rw [intervalIntegral.integral_const,smul_eq_mul];ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hw intervalIntegrable_const
        ((mass_c n d).intervalIntegrable _ _)
      intro x hx
      have he : d^2/2 ≤ barrier n d x := by
        unfold barrier
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
      apply le_of_mul_le_mul_left _ (show 0 < d^2 by positivity)
      apply le_trans _ (mass_barrier n hd (x:=x) ⟨by linarith [hx.1],by linarith [hx.2]⟩)
      nlinarith only [mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2^n by positivity)]

lemma even_survival (m k : ℕ) {d : ℝ} (hd : 0 < d) (hk : 8*((2*k:ℕ):ℝ) ≤ d^2) :
    denom (2*m) d * (2:ℝ)^(2*k)/4 ≤ denom (2*m+2*k) d := by
  have h := concat_even hd m k
  rw [Nat.mul_add] at h
  apply le_of_mul_le_mul_right _ hd
  nlinarith only [h,mul_le_mul_of_nonneg_left (short_survival _ hd hk) (denom_pos (2*m) hd).le]

/-- Conditional probability of surviving the last 2k steps is bounded
below independently of the length and parity of the prefix. -/
theorem block_survival (m k : ℕ) {d : ℝ} (hd : 0 < d) (hk : 8*((2*k:ℝ)+2) ≤ d^2) :
    denom m d * (2:ℝ)^(2*k)/4 ≤ denom (m+2*k) d := by
  obtain ⟨j,hj⟩ : ∃ j, m=2*j ∨ m=2*j+1 := ⟨m/2,by omega⟩
  rcases hj with h|h
  · rw [h]
    exact even_survival j k hd (by push_cast;linarith)
  · rw [h]
    have he := even_survival j (k+1) hd (by push_cast; linarith)
    rw [show 2*j+2*(k+1) = 2*j+1+2*k+1 by omega,show 2*(k+1) = 2*k+2 by omega,pow_add] at he
    have hn := denom_next hd (2*j+1+2*k)
    have hm := mul_le_mul_of_nonneg_right (denom_next hd (2*j))
      (show (0:ℝ) ≤ 2^(2*k) by positivity)
    nlinarith only [he,hn,hm]

#print axioms short_survival
#print axioms block_survival
end
end Slit
