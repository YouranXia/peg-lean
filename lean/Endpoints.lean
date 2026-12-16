import Smoothing

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

lemma killed_bump {d x s : ℝ} (hd : 0 < d) (hx : x ∈ Icc 0 d) (hs : 16 ≤ s) (t : ℝ) :
    (∫ y in lo x..hi d x, bump s (y-t)) ≤ 2*(damp s*bump (s+16) (x-t)) := by
  have hf : Continuous (fun y => bump s (y-t)) := (bump_cont hs).comp (by fun_prop)
  have hp : 0 < s := by linarith
  apply le_trans _ (smoothing hs x t)
  apply intervalIntegral.integral_mono_interval (le_max_right _ _) (valid hd hx).1.le
    (min_le_right _ _) _ (hf.intervalIntegrable _ _)
  exact Filter.Eventually.of_forall fun y => by unfold bump; positivity

lemma endpoint_comparison {d s : ℝ} (hd : 0 < d) (hs : 16 ≤ s) (n : ℕ) (t : ℝ)
    {x : ℝ} (hx : x ∈ Icc 0 d) :
    s*mass n d x - endSq n d x t ≤
      (2:ℝ)^n*amp s n*s*bump (spread s n) (x-t) := by
  have hp : 0 < s := by linarith
  induction n generalizing x with
  | zero =>
    simp only [mass,endSq,pow_zero,amp,one_mul,mul_one,spread,Nat.cast_zero,mul_zero,add_zero,bump]
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((x-t)^2)]
  | succ n ih =>
    obtain ⟨hw,ha,hb⟩ := valid hd hx
    have hs' := spread_ge hs n
    have hf : Continuous (fun y => bump (spread s n) (y-t)) := (bump_cont hs').comp (by fun_prop)
    have hq := amp_pos hs n
    rw [mass,endSq,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
      ((show Continuous (fun y => s * mass n d y) from continuous_const.mul (mass_c n d)).intervalIntegrable _ _)
      ((endSq_c n d t).intervalIntegrable _ _)]
    calc
      _ ≤ ∫ y in lo x..hi d x, (2:ℝ)^n*amp s n*s*bump (spread s n) (y-t) := by
        apply intervalIntegral.integral_mono_on hw.le
          (((show Continuous (fun y => s * mass n d y) from continuous_const.mul (mass_c n d)).sub (endSq_c n d t)).intervalIntegrable _ _)
          ((continuous_const.mul hf).intervalIntegrable _ _)
        intro y hy
        exact ih ⟨ha.trans hy.1,hy.2.trans hb⟩
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        apply (mul_le_mul_of_nonneg_left (killed_bump hd hx hs' t) (by positivity)).trans
        rw [amp,spread_succ,pow_succ]
        exact le_of_eq (by ring)

lemma vertical_bound {d s : ℝ} (hd : 0 < d) (hs : 16 ≤ s) (n : ℕ) :
    (s-vertical n d)*survival n d ≤ s*amp s n := by
  have hp : 0 < s := by linarith
  have ht : 0 < spread s n := by linarith [spread_ge hs n]
  have h : s*denom n d - (∫ x in (0:ℝ)..d, endSq n d x x) ≤ d*(2^n*amp s n*s) := by
    unfold denom
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
      ((show Continuous (fun y => s * mass n d y) from continuous_const.mul (mass_c n d)).intervalIntegrable _ _)
      ((endSq_diag n d).intervalIntegrable _ _)]
    calc
      _ ≤ ∫ _ in (0:ℝ)..d, 2^n*amp s n*s := by
        apply intervalIntegral.integral_mono_on hd.le
          (((show Continuous (fun y => s * mass n d y) from continuous_const.mul (mass_c n d)).sub (endSq_diag n d)).intervalIntegrable _ _)
          intervalIntegrable_const
        intro x hx
        simpa [bump,ht.ne'] using endpoint_comparison hd hs n x hx
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  unfold survival vertical
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (denom_pos n hd).ne']
  linarith only [h]

private lemma last_integral (a b t : ℝ) (hw : 1 ≤ b-a) :
    (1:ℝ)/12 * (b-a) ≤ ∫ y in a..b, (y-t)^2 := by
  have h : (∫ y in a..b, (y-t)^2) = (b-a)*((b-a)^2/12 + ((a+b)/2-t)^2) := by
    calc
      _ = ∫ y in a..b, y^2 + (-2*t)*y + t^2 := by
        apply intervalIntegral.integral_congr; intro y _; dsimp only; ring
      _ = _ := by
        rw [intervalIntegral.integral_add
          (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const,
          intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
            (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,
          integral_pow,integral_id]
        norm_num
        ring
  rw [h,mul_comm (1/12:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  nlinarith [sq_nonneg ((a+b)/2-t)]

lemma last_step {d : ℝ} (hd : 1 ≤ d) (n : ℕ) (t : ℝ) {x : ℝ} (hx : x ∈ Icc 0 d) :
    (1:ℝ)/12 * mass (n+1) d x ≤ endSq (n+1) d x t := by
  have hp : 0 < d := by linarith
  induction n generalizing x with
  | zero =>
    simp only [mass,endSq,intervalIntegral.integral_const,smul_eq_mul,mul_one]
    apply last_integral
    unfold lo hi
    rw [le_sub_iff_add_le,le_min_iff,add_max]
    exact ⟨max_le (by linarith) (by linarith [hx.2]),max_le (by linarith [hx.1]) (by linarith)⟩
  | succ n ih =>
    obtain ⟨hw,ha,hb⟩ := valid hp hx
    rw [mass,endSq,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hw.le
      ((continuous_const.mul (mass_c (n+1) d)).intervalIntegrable _ _)
      ((endSq_c (n+1) d t).intervalIntegrable _ _)
    intro y hy
    exact ih ⟨ha.trans hy.1,hy.2.trans hb⟩

lemma vertical_basic {d : ℝ} (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) : (1:ℝ)/12 ≤ vertical n d := by
  have hp : 0 < d := by linarith
  cases n with
  | zero => simp at hn
  | succ n =>
    rw [vertical,le_div_iff₀ (denom_pos _ hp),denom,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hp.le
      ((continuous_const.mul (mass_c (n+1) d)).intervalIntegrable _ _)
      ((endSq_diag (n+1) d).intervalIntegrable _ _) (fun x hx => last_step hd n x hx)

/-- A direct substitute for the small-ball step of Lemma 7. No spectrum,
probability density or Fourier inversion assumption is used. -/
theorem vertical_of_survival {d q : ℝ} (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n)
    (hq : 0 < q) (hz : q ≤ survival n d) :
    (q/2)^256 / 192 * (n:ℝ) ≤ vertical n d := by
  let s := (q/2)^256 * (n:ℝ)
  have he : (q/2)^256 / 192 * (n:ℝ) = s/192 := by unfold s; ring
  rw [he]
  by_cases hs : 16 ≤ s
  · have hp : 0 < d := by linarith
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have ha : amp s n ≤ q/2 := by
      have h₁ : (n:ℝ) ≤ spread s n := by unfold spread; linarith
      have h₂ : amp s n ^ 256 * (n:ℝ) ≤ s :=
        (mul_le_mul_of_nonneg_left h₁ (pow_nonneg (amp_pos hs n).le 256)).trans (amp_bound hs n)
      exact le_of_pow_le_pow_left₀ (by norm_num : (256:ℕ) ≠ 0) (show (0:ℝ) ≤ q/2 by positivity)
        (le_of_mul_le_mul_right h₂ hn')
    have h₃ := (vertical_bound hp hs n).trans (mul_le_mul_of_nonneg_left ha (by linarith))
    apply le_of_mul_le_mul_right _ (hq.trans_le hz)
    nlinarith only [h₃,mul_le_mul_of_nonneg_left hz (show 0 ≤ s by linarith),
      mul_nonneg (show 0 ≤ s by linarith) hq.le]
  · linarith [vertical_basic hd hn]

#print axioms vertical_basic
#print axioms vertical_of_survival
end
end Slit
