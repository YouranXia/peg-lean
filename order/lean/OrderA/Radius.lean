import OrderA.Spectrum
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace OrderA
open Matrix

/-- The product matrix with its entries viewed as complex numbers. -/
noncomputable def complexP (w : Word) : Matrix (Fin 2) (Fin 2) ℂ :=
  (P w).map (fun x : ℝ ↦ (x : ℂ))

/-- The larger real root has maximum modulus among all complex characteristic roots. -/
theorem radius_isGreatest (w : Word) :
    IsGreatest {t : ℝ | ∃ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - complexP w).det = 0 ∧
      t = ‖z‖} (rho w) := by
  have factor (z : ℂ) :
      (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - complexP w).det =
        (z - ↑(rho w)) * (z - ↑(Z w - rho w)) := by
    have hroot := congrArg (fun x : ℝ ↦ (x : ℂ)) (rad_root w)
    simp [Z, trace_fin_two, det_fin_two] at hroot
    simp [complexP, Z, trace_fin_two, det_fin_two]
    linear_combination hroot
  have hn : ‖(rho w : ℂ)‖ = rho w := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rho_nonneg w)]
  refine ⟨⟨↑(rho w), ?_, hn.symm⟩, ?_⟩
  · rw [factor, sub_self, zero_mul]
  · rintro _ ⟨z, hz, rfl⟩
    rw [factor, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | rfl
    · exact hn.le
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor
      · have ht : 0 ≤ Z w := by
          rw [Z, trace_fin_two]
          exact add_nonneg (nonneg_matrix w 0 0) (nonneg_matrix w 1 1)
        linarith only [ht]
      · unfold Z rho rad
        linarith only [Real.sqrt_nonneg ((P w).trace ^ 2 - 4 * (P w).det)]

/-- The explicit formula for `rho` gives the maximum norm on the complex spectrum. -/
theorem radius_spectrum_isGreatest (w : Word) :
    IsGreatest ((fun z : ℂ ↦ ‖z‖) '' spectrum ℂ (complexP w)) (rho w) := by
  have hm (z : ℂ) : z ∈ spectrum ℂ (complexP w) ↔
      (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - complexP w).det = 0 := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
  convert radius_isGreatest w using 1
  ext t
  simp only [Set.mem_image, Set.mem_setOf_eq, hm, @eq_comm ℝ _ t]

end OrderA
