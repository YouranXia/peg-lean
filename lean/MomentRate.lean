import LossRate
import FiniteExit
import MomentDecay

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

open Filter Topology

/-- Compare a sequence vanishing at infinity with the tail of a decreasing sequence. -/
lemma tail_compare {f z : ℕ → ℝ} {n : ℕ} {K : ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 0))
    (hs : ∀ i, n ≤ i → |f i - f (i+1)| ≤ K*(z i - z (i+1))) :
    |f n| ≤ K*z n := by
  have he (i : ℕ) (hi : n ≤ i) : |f n - f i| ≤ K*(z n - z i) := by
    induction i,hi using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have ht := abs_sub_le (f n) (f i) (f (i+1))
      linarith only [ht,ih,hs i hi]
  have h := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x:=f n)).sub hf).abs
    (((tendsto_const_nhds (x:=z n)).sub hz).const_mul K)
    (eventually_atTop.2 ⟨n,he⟩)
  simpa using h

def momentGap (d : ℝ) (n : ℕ) :=
  moment2 d n / (d*2^n) - B*d^2/2 * survival n d

def momentCost (d : ℝ) (n : ℕ) := 20002*d + 1200000*d^4/((n:ℝ)+1)

lemma moment_change {d : ℝ} (hd : 0 < d) (n : ℕ) :
    let e := (2*d^2/Real.pi^2) * loss n d - survival n d/3
    e ≤ momentGap d n - momentGap d (n+1) ∧
      momentGap d n - momentGap d (n+1) ≤ e + (d+1)*loss n d := by
  have hq := (show 0 < 2*(d*2^n) by positivity)
  obtain ⟨hl,hu⟩ := finite_exit hd n
  let t := 2*(moment2 d n + denom n d/3) - moment2 d (n+1)
  have hm : momentGap d n - momentGap d (n+1) =
      t/(2*(d*2^n)) - B*d^2/2*loss n d - survival n d/3 := by
    unfold t momentGap loss survival
    rw [pow_succ]
    ring
  have he : loss n d = (2*denom n d - denom (n+1) d)/(2*(d*2^n)) := by
    unfold loss survival
    rw [pow_succ]
    ring
  have h₁ : (d/2)^2*loss n d ≤ t/(2*(d*2^n)) := by
    rw [he,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hl hq.le
  have h₂ : t/(2*(d*2^n)) ≤ (d/2+1)^2*loss n d := by
    rw [he,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hu hq.le
  dsimp only
  rw [hm]
  have hb : B*d^2/2 = (d/2)^2-2*d^2/Real.pi^2 := by unfold B; ring
  rw [hb]
  constructor <;> linarith only [h₁,h₂]

variable {d r : ℝ} {φ : ℝ → ℝ} (h : Principal d r φ)
include h
theorem Principal.moment_rate (n : ℕ) :
    |moment2 d n - B*d^2/2 * denom n d| ≤ momentCost d n * denom n d := by
  have hp := h.dp
  have hf : Tendsto (momentGap d) atTop (𝓝 0) := by
    simpa only [mul_zero,sub_zero] using
      (h.moment_decay.sub (h.surv_decay.const_mul (B*d^2/2)))
  have hs (i : ℕ) (hi : n ≤ i) :
      |momentGap d i - momentGap d (i+1)| ≤ momentCost d n * loss i d := by
    obtain ⟨hl,hu⟩ := moment_change hp i
    obtain ⟨hb,hc⟩ := abs_le.mp (h.calibrated_loss i)
    have hj : 1200000*d^4/((i:ℝ)+1) ≤ 1200000*d^4/((n:ℝ)+1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.add_le_add_right hi 1)
    have hm := mul_le_mul_of_nonneg_right hj (loss_nonneg hp i)
    have hw := mul_le_mul_of_nonneg_right h.wide (loss_nonneg hp i)
    unfold momentCost
    rw [abs_le]
    constructor <;> linarith only [hl,hu,hb,hc,hm,hw,loss_nonneg hp i]
  have ht := tail_compare hf h.surv_decay hs
  unfold momentGap survival at ht
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos (by positivity : 0 < d*2^n),
    ← mul_div_assoc] at ht
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < d*2^n)).mp ht

#print axioms Principal.moment_rate

end
end Slit
