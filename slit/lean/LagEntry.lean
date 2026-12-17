import BoxFubini

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Integrating a weighted lag joins two paths by one admissible step. -/
private lemma lag_step {d : ℝ} (hd : 0 < d) (j k : ℕ) {w : ℝ → ℝ} (hw : Continuous w) :
    (∫ t in (-1 : ℝ)..1, w t * lag (cutMass j d) (cutMass k d) t) =
      ∫ x in (0 : ℝ)..d, mass j d x * ∫ y in lo x..hi d x, w (y - x) * mass k d y := by
  have hs := lag_swap hd (clip_integrable d (mass_c j d)) (mass_c k d) hw 0
  simp only [zero_add, add_zero, clip] at hs
  unfold cutMass
  rw [hs, intervalIntegral.integral_of_le hd.le, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    dsimp only
    rw [indicator_mul_left]
    by_cases hx : x ∈ Icc 0 d
    · rw [← allowed_step hd hx (fun y ↦ w (y - x) * mass k d y)]
      simp only [indicator_mul_right (Icc 0 d) (fun y ↦ w (y - x)) (mass k d),
        add_sub_cancel_left]
    · rw [indicator_of_notMem hx, zero_mul, zero_mul]

/-- The quadratic lag weight gives the insertion at the joining step. -/
theorem lag_entry {d : ℝ} (hd : 0 < d) (j k : ℕ) :
    (∫ t in (-1 : ℝ)..1, (1 / 3 - t ^ 2) * lag (cutMass j d) (cutMass k d) t) =
      entry d j k := by
  exact lag_step hd j k (w := fun t ↦ 1 / 3 - t ^ 2) (by fun_prop)

/-- The constant lag weight counts the mass of the joined path. -/
lemma lag_mass {d : ℝ} (hd : 0 < d) (j k : ℕ) :
    (∫ t in (-1 : ℝ)..1, lag (cutMass j d) (cutMass k d) t) = denom (j + k + 1) d := by
  have hs := lag_step hd j k (w := fun _ ↦ 1) continuous_const
  simp only [one_mul] at hs
  rw [hs]
  exact mass_pair hd j (k + 1)

#print axioms lag_entry
#print axioms lag_mass

end
end Slit
