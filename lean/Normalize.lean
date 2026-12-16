import StrictMode

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Rescale a nonzero, nonnegative mode to a positive mode of mean square one. -/
theorem normalize_eigen {d R : ℝ} {f : ℝ → ℝ} (hd : 0 < d) (hr : 1 ≤ R)
    (hf : Continuous f) (hn : ∀ x ∈ Icc 0 d, 0 ≤ f x)
    (he : ∀ x ∈ Icc 0 d, (∫ y in lo x..hi d x, f y) = R * f x)
    (hex : ∃ y ∈ Icc 0 d, 0 < f y) :
    ∃ φ : ℝ → ℝ, Eigen d (R / 2) φ ∧ ∀ x ∈ Icc 0 d, 0 < φ x := by
  have hp := positive_eigen hd hf hn he hex
  have h0 := hp 0 ⟨le_rfl, hd.le⟩
  let J := ∫ x in (0 : ℝ)..d, f x * f x
  have hJ : 0 < J := intervalIntegral.integral_pos hd (hf.mul hf).continuousOn
    (fun x _ ↦ mul_self_nonneg (f x)) ⟨0, ⟨le_rfl, hd.le⟩, mul_pos h0 h0⟩
  let c := Real.sqrt (d / J)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hd hJ)
  have hc2 : c ^ 2 = d / J := Real.sq_sqrt (div_pos hd hJ).le
  refine ⟨fun x ↦ c * f x, ⟨hd, by linarith, continuous_const.mul hf, ?_, ?_⟩,
    fun x hx ↦ mul_pos hc (hp x hx)⟩
  · intro x hx
    rw [intervalIntegral.integral_const_mul, he x hx]
    ring
  · calc
      _ = ∫ x in (0 : ℝ)..d, c ^ 2 * (f x * f x) := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only
        ring
      _ = c ^ 2 * J := intervalIntegral.integral_const_mul _ _
      _ = d := by rw [hc2, div_mul_cancel₀ _ hJ.ne']

#print axioms normalize_eigen
end
end Slit
