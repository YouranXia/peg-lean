import BoxFourth

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

def workForm (d : ℝ) (f g : ℝ → ℝ) :=
  ∫ t in (0:ℝ)..1, (3/5-t^2)*(lag (clip d f) (clip d g) 0 - lag (clip d f) (clip d g) t)

variable {d : ℝ} {f g : ℝ → ℝ}

lemma box_sq_int (d : ℝ) (hf : Continuous f) :
    Integrable (fun x ↦ boxMean (clip d f) x * boxMean (clip d f) x) := by
  let p := boxMean (clip d f)
  have hi : IntegrableOn (fun x ↦ p x*p x) (Icc (-1) (d+1)) :=
    ((box_clip_c d hf).mul (box_clip_c d hf)).integrableOn_Icc
  have he : (Icc (-1) (d+1)).indicator (fun x ↦ p x*p x) = fun x ↦ p x*p x := by
    funext x
    by_cases hx : x ∈ Icc (-1) (d+1)
    · rw [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx,p,box_clip_zero d f hx,zero_mul]
  exact he ▸ hi.integrable_indicator measurableSet_Icc

lemma clip_box_int (d : ℝ) (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun x ↦ clip d f x * boxMean (clip d g) x) := by
  have he : (fun x ↦ clip d f x * boxMean (clip d g) x) =
      clip d (fun x ↦ f x*boxMean (clip d g) x) := by
    funext x
    by_cases hx : x ∈ Icc 0 d <;> simp [clip,hx]
  rw [he]
  exact clip_integrable d (hf.mul (box_clip_c d hg))

lemma defect_sq (hd : 0 < d) (hf : Continuous f) :
    let F := clip d f
    let P := boxMean F
    Integrable (fun x ↦ (defect d f x)^2) ∧
      (∫ x : ℝ, (defect d f x)^2) = acorr F 0 - 2*lag F P 0 + acorr P 0 := by
  intro F P
  have h₁ : Integrable (fun x ↦ F x * F x) := by
    simpa only [add_zero] using clip_pair_int hd hf hf 0 0
  have h₂ : Integrable (fun x ↦ 2*(F x * P x)) := (clip_box_int d hf hf).const_mul 2
  have h₃ : Integrable (fun x ↦ P x * P x) := box_sq_int d hf
  have he : (fun x ↦ (defect d f x)^2) =
      (fun x ↦ (F x*F x - 2*(F x*P x)) + P x*P x) := by
    funext x
    change (F x-P x)^2 = _
    ring
  rw [he]
  refine ⟨(h₁.sub h₂).add h₃,?_⟩
  have h₄ : Integrable (fun x ↦ F x*F x-2*(F x*P x)) := h₁.sub h₂
  rw [integral_add h₄ h₃,
    integral_sub h₁ h₂,integral_const_mul]
  simp only [acorr,lag,add_zero]

theorem form_bound (hd : 0 < d) (hf : Continuous f) :
    0 ≤ workForm d f f ∧ workForm d f f ≤ ∫ x : ℝ, (defect d f x)^2 := by
  let F := clip d f
  let E := fun t ↦ acorr F 0 - acorr F t
  have hc : Continuous E := continuous_const.sub (lag_clip_c hd hf hf)
  have he (t : ℝ) : E (-t) = E t := by unfold E;rw [acorr_even]
  have hp (u v : ℝ) : 0 ≤ triDiff E u v := by
    unfold triDiff E
    linarith only [acorr_four (f:=F) (clip_pair_int hd hf hf) u v]
  have ht := triangle_compare hc he hp
  refine ⟨ht.1,ht.2.trans_eq ?_⟩
  exact (fourth_box hd hf).trans (defect_sq hd hf).2.symm

#print axioms form_bound

end
end Slit
