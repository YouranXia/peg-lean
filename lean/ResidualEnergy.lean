import ResidualInside
import ResidualOutside
import ResidualStrip
import BoxQuadratic

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

variable {d r : ℝ} {φ : ℝ → ℝ} (h : Principal d r φ)
include h

lemma Principal.fringe (n : ℕ) {x : ℝ} (hx : x ≤ 0 ∨ d ≤ x) :
    (defect d (density d r n) x)^2 ≤ 64*(budget d r n)^2 := by
  have hb := h.budget_nn n
  have ht : |defect d (density d r n) x| ≤ 8*budget d r n := by
    by_cases hx' : x ∈ Icc 0 d
    · rw [abs_of_nonneg (h.defect_nonneg n hx')]
      linarith only [h.inner_defect_le n hx',hb]
    obtain ⟨h₁,h₂⟩ := h.outside_mean n hx
    rw [defect,clip,indicator_of_notMem hx',zero_sub,abs_neg]
    change |boxMean (clip d (density d r n)) x| ≤ _
    rw [abs_of_nonneg h₁]
    apply h₂.trans
    apply (h.edge_le n).trans
    unfold budget
    split <;> linarith [h.flow_nn (n-1)]
  linarith only [pow_le_pow_left₀ (abs_nonneg _) ht 2,sq_abs (defect d (density d r n) x)]

theorem Principal.residual_energy (n : ℕ) :
    workForm d (density d r n) (density d r n) ≤ 129*(budget d r n)^2 := by
  let f := density d r n
  let F := fun x ↦ (defect d f x)^2
  have hp := h.dp
  have hi : Integrable F := (defect_sq hp (density_c d r n)).1
  have he : (Icc (-1) (d+1)).indicator F = F := by
    funext x
    by_cases hx : x ∈ Icc (-1) (d+1)
    · rw [indicator_of_mem hx]
    · have ht : x ∉ Icc 0 d := fun hh ↦ hx ⟨by linarith [hh.1],by linarith [hh.2]⟩
      rw [indicator_of_notMem hx]
      unfold F defect
      rw [box_clip_zero _ _ hx,clip,indicator_of_notMem ht]
      norm_num
  have hm : (∫ x : ℝ, F x) = (∫ x in (-1:ℝ)..0, F x) + (∫ x in (0:ℝ)..d, F x) +
      ∫ x in d..d+1, F x := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable,
      intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable,
      intervalIntegral.integral_of_le (by linarith),← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc,he]
  have hl : (∫ x in (-1:ℝ)..0, F x) ≤ 64*(budget d r n)^2 := by
    have hle : (∫ x in (-1:ℝ)..0, F x) ≤ ∫ _ in (-1:ℝ)..0, 64*(budget d r n)^2 :=
      intervalIntegral.integral_mono_on (by norm_num) hi.intervalIntegrable intervalIntegrable_const
        (fun _ hx ↦ h.fringe n (Or.inl hx.2))
    simpa using hle
  have hu : (∫ x in d..d+1, F x) ≤ 64*(budget d r n)^2 := by
    have hle : (∫ x in d..d+1, F x) ≤ ∫ _ in d..d+1, 64*(budget d r n)^2 :=
      intervalIntegral.integral_mono_on (by linarith) hi.intervalIntegrable intervalIntegrable_const
        (fun _ hx ↦ h.fringe n (Or.inr hx.1))
    simpa using hle
  apply (form_bound hp (density_c d r n)).2.trans
  change (∫ x : ℝ, F x) ≤ _
  have hj : (∫ x in (0:ℝ)..d, F x) ≤ (budget d r n)^2 := h.inner_energy n
  linarith only [hl,hu,hm,hj]

#print axioms Principal.residual_energy

end
end Slit
