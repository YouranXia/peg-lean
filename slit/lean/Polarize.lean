import BoxQuadratic

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Clipped correlations are linear in the first argument. -/
private lemma lag_affine_left {d : ℝ} (hd : 0 < d) {f g h : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (c t : ℝ) :
    lag (clip d (fun x ↦ f x + c * g x)) (clip d h) t =
      lag (clip d f) (clip d h) t + c * lag (clip d g) (clip d h) t := by
  have h₁ : Integrable (fun x ↦ clip d f x * clip d h (x + t)) := by
    simpa only [add_zero] using clip_pair_int hd hf hh 0 t
  have h₂ : Integrable (fun x ↦ c * (clip d g x * clip d h (x + t))) := by
    simpa only [add_zero] using (clip_pair_int hd hg hh 0 t).const_mul c
  have he (x : ℝ) : clip d (fun y ↦ f y + c * g y) x = clip d f x + c * clip d g x := by
    by_cases hx : x ∈ Icc 0 d <;> simp [clip, hx]
  unfold lag
  rw [← integral_const_mul, ← integral_add h₁ h₂]
  apply integral_congr_ae
  filter_upwards with x
  rw [he x]
  ring

/-- Integrating the weighted increments preserves a linear identity of lag functions. -/
private lemma integrate_lag_affine {u v w : ℝ → ℝ} (c : ℝ) (hu : Continuous u)
    (hv : Continuous v) (hw : ∀ t, w t = u t + c * v t) :
    (∫ t in (0 : ℝ)..1, (3/5 - t^2) * (w 0 - w t)) =
      (∫ t in (0 : ℝ)..1, (3/5 - t^2) * (u 0 - u t)) +
        c * ∫ t in (0 : ℝ)..1, (3/5 - t^2) * (v 0 - v t) := by
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [hw]
  ring

/-- Positivity on the sum and difference controls both signs of the mixed term. -/
theorem form_mixed {d : ℝ} (hd : 0 < d) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    |workForm d f g + workForm d g f| ≤ workForm d f f + workForm d g g := by
  have hq (c : ℝ) :
      0 ≤ workForm d f f + c * workForm d f g +
        c * (workForm d g f + c * workForm d g g) := by
    let F := fun x ↦ f x + c * g x
    have hF : Continuous F := hf.add (continuous_const.mul hg)
    have left (h : ℝ → ℝ) (hh : Continuous h) :
        workForm d F h = workForm d f h + c * workForm d g h :=
      integrate_lag_affine c (lag_clip_c hd hf hh) (lag_clip_c hd hg hh)
        (lag_affine_left hd hf hg hh c)
    have right (h : ℝ → ℝ) (hh : Continuous h) :
        workForm d h F = workForm d h f + c * workForm d h g := by
      apply integrate_lag_affine c (lag_clip_c hd hh hf) (lag_clip_c hd hh hg)
      intro t
      simpa only [lag_flip] using lag_affine_left hd hf hg hh c (-t)
    have hp := (form_bound hd hF).1
    rw [left F hF, right f hf, right g hg] at hp
    exact hp
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hq 1]
  · linarith only [hq (-1)]

#print axioms form_mixed

end
end Slit
