import Endpoints
import Survival

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

lemma block_comparison {d s : ℝ} (hd : 0 < d) (hs : 16 ≤ s) (m k : ℕ) (t : ℝ)
    {x : ℝ} (hx : x ∈ Icc 0 d) :
    s*mass (m+k) d x - endSq (m+k) d x t ≤
      (2:ℝ)^k*amp s k*s*mass m d x := by
  induction m generalizing x with
  | zero =>
    rw [zero_add,mass,mul_one]
    apply (endpoint_comparison hd hs k t hx).trans
    have hw := spread_ge hs k
    have hp : 0 < s := by linarith
    have ha := amp_pos hs k
    apply mul_le_of_le_one_right (by positivity)
    unfold bump
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [sq_nonneg (x-t)]
  | succ m ih =>
    obtain ⟨hw,ha,hb⟩ := valid hd hx
    have hf : Continuous (fun y => s * mass (m+k) d y) := continuous_const.mul (mass_c _ d)
    rw [Nat.succ_add,mass,endSq,mass,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) ((endSq_c _ d t).intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hw.le
      ((hf.sub (endSq_c _ d t)).intervalIntegrable _ _)
      ((continuous_const.mul (mass_c m d)).intervalIntegrable _ _)
    intro y hy
    exact ih ⟨ha.trans hy.1,hy.2.trans hb⟩

lemma block_bound {d s : ℝ} (hd : 0 < d) (hs : 16 ≤ s) (m k : ℕ)
    (hk : 8*((2*k:ℝ)+2) ≤ d^2) (ha : amp s (2*k) ≤ 1/8) :
    s/2 ≤ vertical (m+2*k) d := by
  have hp : 0 < s := by linarith
  have hf : Continuous (fun y => s * mass (m+2*k) d y) := continuous_const.mul (mass_c _ d)
  have h : s*denom (m+2*k) d - (∫ x in (0:ℝ)..d, endSq (m+2*k) d x x) ≤
      (2:ℝ)^(2*k)*amp s (2*k)*s*denom m d := by
    unfold denom
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
      (hf.intervalIntegrable _ _) ((endSq_diag _ d).intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hd.le
      ((hf.sub (endSq_diag _ d)).intervalIntegrable _ _)
      ((continuous_const.mul (mass_c m d)).intervalIntegrable _ _)
      (fun x hx => block_comparison hd hs m (2*k) x hx)
  rw [vertical,le_div_iff₀ (denom_pos _ hd)]
  have h₁ := mul_le_mul_of_nonneg_left (block_survival m k hd hk) hp.le
  have hm := denom_pos m hd
  have h₂ := mul_le_mul_of_nonneg_right ha (show 0 ≤ (2:ℝ)^(2*k)*s*denom m d by positivity)
  nlinarith only [h,h₁,h₂]

def tiny : ℝ := (1/8)^256
def vLower : ℝ := tiny / (192*32)
lemma tiny_pos : 0 < tiny := by unfold tiny; positivity
lemma tiny_le : tiny ≤ 1 := by
  unfold tiny
  exact pow_le_one₀ (by norm_num) (by norm_num)
lemma vLower_pos : 0 < vLower := by have := tiny_pos; unfold vLower; positivity

lemma tiny_amp (j : ℕ) (hj : 0 < (j:ℝ)) (hs : 16 ≤ tiny*(j:ℝ)) :
    amp (tiny*(j:ℝ)) j ≤ 1/8 := by
  let s := tiny*(j:ℝ)
  have h₁ : (j:ℝ) ≤ spread s j := by unfold spread s; linarith
  have h₂ : amp s j ^ 256 * (j:ℝ) ≤ s :=
    (mul_le_mul_of_nonneg_left h₁ (pow_nonneg (amp_pos hs j).le 256)).trans (amp_bound hs j)
  exact le_of_pow_le_pow_left₀ (by norm_num : (256:ℕ) ≠ 0) (by norm_num)
    (le_of_mul_le_mul_right h₂ hj)

/-- Lemma 7, unconditionally for the actual height integrals. -/
theorem vertical_lower (n : ℕ) (hn : 1 ≤ n) {d : ℝ} (hd : 1 ≤ d) :
    vLower * min (d^2) (n:ℝ) ≤ vertical n d := by
  let r := min (d^2) (n:ℝ)
  have hr : 0 ≤ r := le_min (sq_nonneg _) (by positivity)
  have hv := vertical_basic hd hn
  have hp : 0 < d := by linarith
  have ht := tiny_pos
  change vLower*r ≤ _
  by_cases h : 64 ≤ r
  · let k := ⌊r/32⌋₊
    have hk : (k:ℝ) ≤ r/32 := Nat.floor_le (by positivity)
    have hk' : r/32 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have h₁ : r ≤ d^2 := min_le_left _ _
    have h₂ : r ≤ (n:ℝ) := min_le_right _ _
    have hj : 2*k ≤ n := by exact_mod_cast (show 2*(k:ℝ) ≤ (n:ℝ) by linarith)
    have hj' : 0 < ((2*k:ℕ):ℝ) := by push_cast;linarith
    have hr' : r ≤ 32*((2*k:ℕ):ℝ) := by push_cast;linarith
    have hh : vLower*r ≤ tiny*((2*k:ℕ):ℝ)/192 := by
      unfold vLower
      nlinarith only [mul_le_mul_of_nonneg_left hr' ht.le]
    apply hh.trans
    by_cases hs : 16 ≤ tiny*((2*k:ℕ):ℝ)
    · have hb := block_bound hp hs (n-2*k) k (by linarith) (tiny_amp _ hj' hs)
      rw [Nat.sub_add_cancel hj] at hb
      linarith only [hb,hs]
    · linarith only [hs,hv]
  · unfold vLower
    nlinarith only [mul_le_mul_of_nonneg_right tiny_le hr,h,hv]

#print axioms vertical_lower
end
end Slit
