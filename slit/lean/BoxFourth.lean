import NormalMass
import ClipContinuity
import TriangleCompare

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

variable {d : ℝ} {f C : ℝ → ℝ}

lemma unit_fold (hc : Continuous C) :
    (∫ v in (-1:ℝ)..1, C v) = (∫ v in (0:ℝ)..1, C v) + ∫ v in (0:ℝ)..1, C (-v) := by
  rw [intervalIntegral.integral_comp_neg,neg_zero,add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)).symm

lemma unit_even (hc : Continuous C) (he : ∀ x, C (-x) = C x) :
    (∫ v in (-1:ℝ)..1, C v)/2 = ∫ v in (0:ℝ)..1, C v := by
  rw [unit_fold hc]
  simp_rw [he]
  ring

lemma moving_c (hc : Continuous C) :
    Continuous (fun u ↦ (∫ v in (-1:ℝ)..1, C (u+v))/2) := by
  have h₁ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun (u : ℝ) v ↦ C (u+v)) (μ:=volume) (a₀:=(-1:ℝ))
    (hc.comp (continuous_fst.add continuous_snd))
    (show Continuous (fun _ : ℝ ↦ (1:ℝ)) by fun_prop)
  exact h₁.div_const _

lemma lag_mean_c (hd : 0 < d) (hf : Continuous f) :
    Continuous (lag (clip d f) (boxMean (clip d f))) := by
  exact (moving_c (lag_clip_c hd hf hf)).congr
    (lag_box hd (clip_integrable d hf) hf)

lemma lag_mean_even (hd : 0 < d) (hf : Continuous f) (u : ℝ) :
    lag (clip d f) (boxMean (clip d f)) (-u) =
      lag (clip d f) (boxMean (clip d f)) u := by
  have hq := lag_box hd (clip_integrable d hf) hf
  rw [← hq,← hq]
  have he := intervalIntegral.integral_comp_neg (fun x ↦ acorr (clip d f) (-u+x))
    (a:=(-1:ℝ)) (b:=1)
  rw [neg_neg] at he
  change (∫ x in (-1:ℝ)..1, acorr (clip d f) (-u+x))/2 = _
  rw [← he]
  simp_rw [← neg_add,acorr_even]
  rfl

lemma fourth_slice (hd : 0 < d) (hf : Continuous f) (u : ℝ) :
    let C := acorr (clip d f)
    let P := lag (clip d f) (boxMean (clip d f))
    (∫ v in (0:ℝ)..1, triDiff (fun t ↦ C 0 - C t) u v) =
      C 0 - C u - (∫ v in (0:ℝ)..1, C v) + P u := by
  intro C P
  have hc : Continuous C := lag_clip_c hd hf hf
  have hp : P u = ((∫ v in (0:ℝ)..1, C (u+v)) + ∫ v in (0:ℝ)..1, C (u-v))/2 := by
    unfold P
    rw [← lag_box hd (clip_integrable d hf) hf]
    change (∫ v in (-1:ℝ)..1, C (u+v))/2 = _
    rw [unit_fold (C:=fun v ↦ C (u+v)) (by fun_prop)]
    simp only [sub_eq_add_neg]
  calc
    _ = ∫ v in (0:ℝ)..1, ((C 0-C u) - C v) + (C (u+v)+C (u-v))/2 := by
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only [triDiff]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop)
        (by apply Continuous.intervalIntegrable;fun_prop),
        intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
        intervalIntegral.integral_div,intervalIntegral.integral_add
        (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
        intervalIntegral.integral_const,smul_eq_mul,hp]
      ring

theorem fourth_box (hd : 0 < d) (hf : Continuous f) :
    let F := clip d f
    let P := boxMean F
    (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
      triDiff (fun t ↦ acorr F 0 - acorr F t) u v) =
        acorr F 0 - 2*lag F P 0 + acorr P 0 := by
  intro F P
  have hc : Continuous (acorr F) := lag_clip_c hd hf hf
  have hp : Continuous (lag F P) := lag_mean_c hd hf
  have h₁ : (∫ v in (0:ℝ)..1, acorr F v) = lag F P 0 := by
    rw [← unit_even hc (acorr_even F)]
    simpa only [zero_add] using lag_box hd (clip_integrable d hf) hf 0
  have h₂ : (∫ v in (0:ℝ)..1, lag F P v) = acorr P 0 := by
    rw [← unit_even hp (lag_mean_even hd hf)]
    have he : lag F P = lag P F := by
      funext x
      exact (lag_mean_even hd hf x).symm.trans (lag_flip F P x)
    rw [he]
    simpa only [zero_add] using lag_box hd (box_clip_int d hf) hf 0
  calc
    _ = ∫ u in (0:ℝ)..1, acorr F 0 - acorr F u - (∫ v in (0:ℝ)..1, acorr F v) +
        lag F P u := by
      apply intervalIntegral.integral_congr
      intro u _
      exact fourth_slice hd hf u
    _ = _ := by
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop)
        (hp.intervalIntegrable _ _),intervalIntegral.integral_sub
        (by apply Continuous.intervalIntegrable;fun_prop) intervalIntegrable_const,
        intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
        intervalIntegral.integral_const,intervalIntegral.integral_const,
        smul_eq_mul,smul_eq_mul,h₁,h₂]
      ring

#print axioms fourth_box

end
end Slit
