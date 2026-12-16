import Coefficients
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

open Real

def symbolM (t : ℝ) := ∫ u in (0:ℝ)..1, 1-cos (t*u)
def symbolQ (t : ℝ) := ∫ u in (0:ℝ)..1, (u^2-1/3)*(1-cos (t*u))

lemma quartic {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) :
    |1-cos x-x^2/2| ≤ 192*(1-cos x)^2 := by
  have h₀ : 1/8 ≤ 2/π^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [piBounds.2]
  have hl : x^2 ≤ 8*(1-cos x) := by
    have h := Real.cos_le_one_sub_mul_cos_sq (x:=x) (by rwa [abs_of_nonneg hx])
    nlinarith only [h,mul_le_mul_of_nonneg_right h₀ (sq_nonneg x)]
  have hs : x^4 ≤ 64*(1-cos x)^2 := by
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) hl 2]
  by_cases h : x ≤ 1
  · have he := Real.cos_bound (x:=x) (by rwa [abs_of_nonneg hx])
    rw [abs_of_nonneg hx] at he
    rw [show 1-cos x-x^2/2 = -(cos x-(1-x^2/2)) by ring,abs_neg]
    linarith [sq_nonneg (1-cos x)]
  · have hi : 1 ≤ x^2 := by nlinarith
    have hj : x^2 ≤ x^4 := by nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg x)]
    rw [abs_le]
    constructor <;> linarith [neg_one_le_cos x,cos_le_one x]

lemma local_symbol {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) (hu : u ∈ Icc (0:ℝ) 1) :
    |(u^2-3/5)*(1-cos (t*u)-(t*u)^2/2)| ≤
      64*(6*(1-cos (t*u)) - 3*(sin t)^2*u^2) := by
  have hu1 := hu.1
  have hu2 := hu.2
  have hh : u*sin t ≤ sin (t*u) := by
    simpa [mul_comm u] using strictConcaveOn_sin_Icc.concaveOn.2
      (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
      (show t ∈ Icc 0 π from ⟨ht,ht'⟩) (sub_nonneg.mpr hu2) hu1 (by ring)
  have h₀ : |u^2-3/5| ≤ 1 := by rw [abs_le];constructor <;> nlinarith
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) h₀).trans
  apply (quartic (mul_nonneg ht hu1) (le_trans (mul_le_of_le_one_right ht hu2) ht')).trans
  have h₂ := pow_le_pow_left₀ (mul_nonneg hu1 (sin_nonneg_of_nonneg_of_le_pi ht ht')) hh 2
  nlinarith only [sin_sq_add_cos_sq (t*u),h₂]

lemma correction (t : ℝ) :
    symbolQ t - 4/15*symbolM t = ∫ u in (0:ℝ)..1, (u^2-3/5)*(1-cos (t*u)) := by
  unfold symbolQ symbolM
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  ring

lemma corrected (t : ℝ) :
    symbolQ t - 4/15*symbolM t =
      ∫ u in (0:ℝ)..1, (u^2-3/5)*(1-cos (t*u)-(t*u)^2/2) := by
  have h : (∫ u in (0:ℝ)..1, (t^2/2)*u^4 - (3*t^2/10)*u^2) = 0 := by
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop)
      (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,integral_pow,integral_pow]
    norm_num
    ring
  rw [correction,← sub_zero (∫ u in (0:ℝ)..1, (u^2-3/5)*(1-cos (t*u)))]
  conv_lhs => rhs;rw [← h]
  rw [← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop)
      (by apply Continuous.intervalIntegrable;fun_prop)]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  ring

lemma symbol_small {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) :
    |symbolQ t-4/15*symbolM t| ≤ 64*(6*symbolM t-(sin t)^2) := by
  rw [corrected]
  apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
  calc
    _ ≤ ∫ u in (0:ℝ)..1, 64*(6*(1-cos (t*u))-3*(sin t)^2*u^2) :=
      intervalIntegral.integral_mono_on zero_le_one
        (by apply Continuous.intervalIntegrable;fun_prop)
        (by apply Continuous.intervalIntegrable;fun_prop) (fun _ hu => local_symbol ht ht' hu)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
          (by apply Continuous.intervalIntegrable;fun_prop)
          (by apply Continuous.intervalIntegrable;fun_prop),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_pow]
      unfold symbolM
      norm_num
      ring

lemma symbol_large {t : ℝ} (ht : π ≤ t) :
    |symbolQ t-4/15*symbolM t| ≤ 64*(6*symbolM t-(sin t)^2) := by
  have hp : 0 < t := by linarith [pi_pos]
  have he : 1/2 ≤ symbolM t := by
    unfold symbolM
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (by apply Continuous.intervalIntegrable;fun_prop),
      intervalIntegral.integral_const,smul_eq_mul,
      intervalIntegral.integral_comp_mul_left Real.cos hp.ne',integral_cos]
    simp only [mul_zero,mul_one,sin_zero,sub_zero,smul_eq_mul,← div_eq_inv_mul]
    have hs : sin t/t ≤ 1/2 := by
      rw [div_le_iff₀ hp]
      linarith [sin_le_one t,pi_gt_three]
    linarith
  rw [correction]
  apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
  apply le_trans (b:=symbolM t)
  · apply intervalIntegral.integral_mono_on zero_le_one
      (by apply Continuous.intervalIntegrable;fun_prop)
      (by apply Continuous.intervalIntegrable;fun_prop)
    intro u hu
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (cos_le_one (t*u)))]
    apply mul_le_of_le_one_left (sub_nonneg.mpr (cos_le_one _))
    rw [abs_le]
    constructor <;> nlinarith [hu.1,hu.2]
  · linarith [sin_sq_le_one t]

/-- A global pointwise version of (12), with an explicit constant. -/
theorem symbol_bound (t : ℝ) :
    |symbolQ t-4/15*symbolM t| ≤ 64*(6*symbolM t-(sin t)^2) := by
  have h : ∀ x : ℝ, 0 ≤ x → |symbolQ x-4/15*symbolM x| ≤ 64*(6*symbolM x-(sin x)^2) := by
    intro x hx
    exact (le_total x π).elim (symbol_small hx) symbol_large
  rcases le_total 0 t with ht|ht
  · exact h t ht
  · simpa only [symbolM,symbolQ,neg_mul,cos_neg,sin_neg,neg_sq] using h (-t) (neg_nonneg.mpr ht)

theorem symbol_energy (t : ℝ) : (sin t)^2 ≤ 6*symbolM t := by
  linarith [symbol_bound t,abs_nonneg (symbolQ t-4/15*symbolM t)]

#print axioms symbol_bound
#print axioms symbol_energy

/-- Integrate the multiplier estimate against any positive spectral measure.
In (9) the measure is the push-forward of |f̂|² dξ by ξ ↦ hξ. -/
theorem integrated_symbol {μ : Measure ℝ}
    (hm : Integrable symbolM μ) (hq : Integrable symbolQ μ)
    (hu : Integrable (fun t : ℝ => (sin t)^2) μ) :
    |(∫ t, symbolQ t ∂μ) - 4/15*(∫ t, symbolM t ∂μ)| ≤
      64*(6*(∫ t, symbolM t ∂μ) - ∫ t, (sin t)^2 ∂μ) := by
  have hc : Integrable (fun x => 4/15*symbolM x) μ := hm.const_mul _
  have hd : Integrable (fun x => 6*symbolM x) μ := hm.const_mul _
  rw [← integral_const_mul,← integral_sub hq hc,
    ← integral_const_mul 6,← integral_sub hd hu,← integral_const_mul]
  apply le_trans (b:= ∫ t, |symbolQ t - 4/15*symbolM t| ∂μ)
  · simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ:=μ) (fun t => symbolQ t-4/15*symbolM t))
  · exact integral_mono (hq.sub hc).abs ((hd.sub hu).const_mul _) symbol_bound

#print axioms integrated_symbol
end
end Slit
