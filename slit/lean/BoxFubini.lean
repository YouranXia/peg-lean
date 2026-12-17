import Box

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

variable {d : ℝ} {f g w : ℝ → ℝ}

lemma box_clip (d : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    boxMean (clip d g) x = (∫ y in lo x..max (lo x) (hi d x), g y)/2 := by
  unfold boxMean clip
  rw [intervalIntegral.integral_comp_add_left, ← sub_eq_add_neg,
    intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Icc, inter_comm, Icc_inter_Icc]
  change (∫ y in Icc (lo x) (hi d x), g y)/2 = _
  by_cases hh : lo x ≤ hi d x
  · rw [max_eq_right hh,intervalIntegral.integral_of_le hh,← integral_Icc_eq_integral_Ioc]
  · rw [max_eq_left (le_of_not_ge hh),Icc_eq_empty hh]
    simp

lemma box_clip_c (d : ℝ) (hg : Continuous g) : Continuous (boxMean (clip d g)) := by
  have h₁ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun (_ : ℝ) y ↦ g y) (μ:=volume) (a₀:=0) (hg.comp continuous_snd)
    (show Continuous (fun x ↦ max (lo x) (hi d x)) by unfold lo hi; fun_prop)
  have h₂ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun (_ : ℝ) y ↦ g y) (μ:=volume) (a₀:=0) (hg.comp continuous_snd)
    (show Continuous lo by unfold lo;fun_prop)
  apply ((h₁.sub h₂).div_const 2).congr
  intro x
  rw [box_clip]
  congr 1
  exact sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable 0 (lo x)) (hg.intervalIntegrable (lo x) _)).symm

lemma box_clip_zero (d : ℝ) (g : ℝ → ℝ) {x : ℝ} (hx : x ∉ Icc (-1) (d+1)) :
    boxMean (clip d g) x = 0 := by
  have he : hi d x ≤ lo x := by
    rw [mem_Icc,not_and_or] at hx
    unfold lo hi
    rcases hx with h|h
    · exact (min_le_right _ _).trans (le_trans (by linarith : x+1 ≤ 0) (le_max_left _ _))
    · exact (min_le_left _ _).trans (le_trans (by linarith : d ≤ x-1) (le_max_right _ _))
  rw [box_clip,max_eq_left he,intervalIntegral.integral_same,zero_div]

lemma box_clip_int (d : ℝ) (hg : Continuous g) :
    Integrable (boxMean (clip d g)) := by
  have he : (Icc (-1) (d+1)).indicator (boxMean (clip d g)) = boxMean (clip d g) := by
    funext x
    by_cases hx : x ∈ Icc (-1) (d+1)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,box_clip_zero d g hx]
  rw [← he]
  exact (box_clip_c d hg).integrableOn_Icc.integrable_indicator measurableSet_Icc

/-- A lag integral, with a bounded weight, can be evaluated by integrating
the vertical step first. -/
theorem lag_swap (hd : 0 < d) (hf : Integrable f) (hg : Continuous g)
    (hw : Continuous w) (u : ℝ) :
    (∫ t in (-1:ℝ)..1, w t * lag f (clip d g) (u+t)) =
      ∫ x : ℝ, f x * ∫ t in (-1:ℝ)..1, w t * clip d g (x+u+t) := by
  obtain ⟨C,_,hC⟩ := clip_bound hd hg
  have hw' : Integrable w (volume.restrict (Ioc (-1) 1)) := hw.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi : Integrable (fun p : ℝ × ℝ ↦ w p.1*f p.2*clip d g (p.2+u+p.1))
      ((volume.restrict (Ioc (-1) 1)).prod volume) :=
    (hw'.mul_prod hf).mul_bdd
      (((clip_measurable d hg).comp (show Measurable (fun p : ℝ × ℝ ↦ p.2+u+p.1)
        by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ (fun p ↦ hC (p.2+u+p.1)))
  have hi' : Integrable (Function.uncurry (fun t x ↦ w t*f x*clip d g (x+u+t)))
      ((volume.restrict (Ioc (-1) 1)).prod volume) := hi
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  apply Eq.trans _ ((integral_integral_swap hi').trans _)
  · apply integral_congr_ae
    exact ae_of_all _ fun t ↦ by
      dsimp only
      rw [lag,← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by dsimp; rw [← add_assoc,mul_assoc]
  · apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      dsimp only
      rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun t ↦ by dsimp;ring

lemma lag_box (hd : 0 < d) (hf : Integrable f) (hg : Continuous g) (u : ℝ) :
    (∫ t in (-1:ℝ)..1, lag f (clip d g) (u+t))/2 = lag f (boxMean (clip d g)) u := by
  have he := lag_swap hd hf hg (w:=fun _ ↦ 1) continuous_const u
  simp only [one_mul] at he
  rw [he,← integral_div]
  unfold lag boxMean
  simp_rw [mul_div_assoc]

#print axioms lag_box

end
end Slit
