import Box
import Mathlib.Topology.Algebra.Indicator

open MeasureTheory Set Filter
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Two translated continuous functions cut off to a compact interval have integrable product. -/
lemma clip_pair_int {d : ℝ} (hd : 0 < d) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (a b : ℝ) :
    Integrable (fun x : ℝ ↦ clip d f (x + a) * clip d g (x + b)) := by
  obtain ⟨C, _, hC⟩ := clip_bound hd hg
  exact ((clip_integrable d hf).comp_add_right a).mul_bdd (c := C)
    ((clip_integrable d hg).comp_add_right b).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ hC (x + b))

/-- At a fixed lag only the two translated endpoints may cause discontinuities. -/
theorem lag_clip_c {d : ℝ} (hd : 0 < d) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous (lag (clip d f) (clip d g)) := by
  obtain ⟨C, _, hC⟩ := clip_bound hd hg
  rw [continuous_iff_continuousAt]
  intro t
  refine continuousAt_of_dominated
    (F := fun s x : ℝ ↦ clip d f x * clip d g (x + s)) ?_ ?_
    ((clip_integrable d hf).norm.mul_const C) ?_
  · refine Eventually.of_forall fun s ↦ ?_
    simpa only [add_zero] using (clip_pair_int hd hf hg 0 s).aestronglyMeasurable
  · refine Eventually.of_forall fun s ↦ Eventually.of_forall fun x ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC (x + s)) (norm_nonneg _)
  · have hnull : volume ({-t, d - t} : Set ℝ) = 0 :=
      ((finite_singleton (d - t)).insert (-t)).measure_zero _
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    have hboundary : x + t ∉ frontier (Icc 0 d) := by
      rw [mem_compl_iff, mem_insert_iff, mem_singleton_iff] at hx
      rw [frontier_Icc hd.le, mem_insert_iff, mem_singleton_iff]
      rintro (he | he)
      · exact hx (.inl (by linarith))
      · exact hx (.inr (by linarith))
    have hc : ContinuousAt (clip d g) (x + t) :=
      hg.continuousOn.continuousAt_indicator hboundary
    have ha : ContinuousAt (fun s : ℝ ↦ x + s) t := continuousAt_const.add continuousAt_id
    exact continuousAt_const.mul (hc.comp' ha)

#print axioms clip_pair_int
#print axioms lag_clip_c

end
end Slit
