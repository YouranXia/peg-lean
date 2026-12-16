import MassShape
import TranslateGram
import TriangleIntegral

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

def clip (d : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := (Icc 0 d).indicator f
def lag (f g : ℝ → ℝ) (t : ℝ) := ∫ x : ℝ, f x * g (x+t)
def boxMean (f : ℝ → ℝ) (x : ℝ) := (∫ t in (-1:ℝ)..1, f (x+t))/2

lemma lag_diag (f : ℝ → ℝ) : lag f f = acorr f := rfl

lemma lag_flip (f g : ℝ → ℝ) (t : ℝ) : lag f g (-t) = lag g f t := by
  unfold lag
  rw [← integral_add_right_eq_self (fun x ↦ f x * g (x + -t)) t]
  simp only [add_neg_cancel_right,mul_comm]

lemma clip_integrable (d : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : Integrable (clip d f) :=
  hf.integrableOn_Icc.integrable_indicator measurableSet_Icc

lemma clip_measurable (d : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : Measurable (clip d f) :=
  hf.measurable.indicator measurableSet_Icc

lemma clip_bound {d : ℝ} (hd : 0 < d) {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖clip d f x‖ ≤ C := by
  obtain ⟨z,hz,hs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hd.le) hf.norm.continuousOn
  refine ⟨‖f z‖,norm_nonneg _,fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc 0 d
  · rw [clip,indicator_of_mem hx];exact hs hx
  · rw [clip,indicator_of_notMem hx,norm_zero];exact norm_nonneg _

lemma boxMean_eq {d x : ℝ} (hd : 0 < d) (hx : x ∈ Icc 0 d) (f : ℝ → ℝ) :
    boxMean (clip d f) x = (∫ y in lo x..hi d x, f y)/2 := by
  unfold boxMean clip
  rw [allowed_step hd hx]

#print axioms lag_flip
#print axioms boxMean_eq

end
end Slit
