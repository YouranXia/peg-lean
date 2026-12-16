import LagOrder
import ClipContinuity

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Symmetry of the cut masses identifies the reflection integral with twice the lag drop. -/
private lemma reflect_mass {d : ℝ} (hd : 0 < d) (j k : ℕ) (s t : ℝ) :
    Integrable (reflectDiff d s t (cutMass j d) (cutMass k d)) ∧
      (∫ x, reflectDiff d s t (cutMass j d) (cutMass k d) x) =
        2 * (lag (cutMass j d) (cutMass k d) s - lag (cutMass j d) (cutMass k d) t) := by
  refine reflect_integral (clip_pair_int hd (mass_c j d) (mass_c k d)) ?_
  intro x
  have he : |d - x - d / 2| = |x - d / 2| := by
    rw [show d - x - d / 2 = -(x - d / 2) by ring, abs_neg]
  exact le_antisymm (cutMass_order hd k he.ge) (cutMass_order hd k he.le)

/-- Lagged overlap of two path masses decreases on the nonnegative half-line. -/
lemma lag_mass_order {d : ℝ} (hd : 1 ≤ d) (j k : ℕ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    lag (cutMass j d) (cutMass k d) t ≤ lag (cutMass j d) (cutMass k d) s := by
  have hd' : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have h : 0 ≤ ∫ x, reflectDiff d s t (cutMass j d) (cutMass k d) x :=
    integral_nonneg (fun x ↦ reflect_nonneg hd' hs hst j k x)
  rw [(reflect_mass hd' j k s t).2] at h
  linarith

/-- A strip of width one eighth where both reflected terms vanish gives a uniform lag drop. -/
theorem lag_contrast {d a b : ℝ} (hd : 1 ≤ d) {j k : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hj : ∀ x ∈ Icc 0 d, a ≤ mass j d x) (hk : ∀ x ∈ Icc 0 d, b ≤ mass k d x) :
    a * b / 16 ≤ lag (cutMass j d) (cutMass k d) (1 / 4) -
      lag (cutMass j d) (cutMass k d) (1 / 2) := by
  have hd' : 0 < d := lt_of_lt_of_le zero_lt_one hd
  obtain ⟨hi, he⟩ := reflect_mass hd' j k (1 / 4) (1 / 2)
  let F := reflectDiff d (1 / 4) (1 / 2) (cutMass j d) (cutMass k d)
  have hn : ∀ x, 0 ≤ F x := reflect_nonneg hd' (by norm_num) (by norm_num) j k
  have h : (∫ _ in Icc (d - 3 / 8) (d - 1 / 4), a * b) ≤ ∫ x, F x := by
    calc
      _ ≤ ∫ x in Icc (d - 3 / 8) (d - 1 / 4), F x := by
        refine setIntegral_mono_on continuous_const.integrableOn_Icc hi.integrableOn
          measurableSet_Icc ?_
        rintro x ⟨hl, hu⟩
        have hx : x ∈ Icc 0 d := ⟨by linarith, by linarith⟩
        have hs : x + 1 / 4 ∈ Icc 0 d := ⟨by linarith, by linarith⟩
        have hr : d - 1 / 4 - 1 / 2 - x ∉ Icc 0 d := fun h ↦ by linarith [h.1]
        have ht : x + 1 / 2 ∉ Icc 0 d := fun h ↦ by linarith [h.2]
        dsimp only [F, reflectDiff, cutMass]
        rw [indicator_of_mem hx, indicator_of_notMem hr, indicator_of_mem hs,
          indicator_of_notMem ht, sub_zero, sub_zero]
        exact mul_le_mul (hj x hx) (hk _ hs) hb (ha.trans (hj x hx))
      _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ hn)
  dsimp only [F] at h
  rw [he, setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at h
  linarith

#print axioms lag_mass_order
#print axioms lag_contrast

end
end Slit
