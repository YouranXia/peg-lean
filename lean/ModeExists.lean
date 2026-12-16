import IterateLimit
import Normalize
import LiftSquare
import SmoothLimit

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

open Filter Topology

/-- The limit of the odd iterates solves the squared eigenvalue equation.
Its integral is at least one, so the limit is nonzero. -/
theorem square_limit_strong {d : ℝ} (hd : 1 ≤ d) :
    ∃ (R : ℝ) (g : ℝ → ℝ), 1 ≤ R ∧ (∀ n, ratio d n ≤ R) ∧ Continuous g ∧
      (∀ x ∈ Icc 0 d, 0 ≤ g x) ∧ (∀ x ∈ Icc 0 d, smooth d (smooth d g) x = R*g x) ∧
      1 ≤ ∫ x in (0:ℝ)..d, g x := by
  have hp : 0 < d := by linarith
  obtain ⟨g,hg,hu⟩ := odd_limit hd
  obtain ⟨R,hR,hr⟩ := ratio_limit hd
  have h₁ := smooth_limit hp (oddDens_c d) hg hu
  have h₂ := smooth_limit hp (fun n ↦ avg_c d (oddDens_c d n)) (avg_c d hg) h₁
  refine ⟨R,g,hR,?_,hg,?_,?_,?_⟩
  · intro n
    apply ge_of_tendsto hr
    filter_upwards [eventually_ge_atTop n] with i hi
    exact ratio_mono hp hi
  · intro x hx
    apply ge_of_tendsto (hu.tendsto_at hx)
    filter_upwards with n
    rw [oddDens_eq]
    exact div_nonneg (mass_pos _ hp hx).le (denom_pos _ hp).le
  · intro x hx
    have h₃ : Tendsto (fun n ↦ oddDens d (n+1) x) atTop (𝓝 (g x)) :=
      (hu.tendsto_at hx).comp (tendsto_add_atTop_nat 1)
    apply tendsto_nhds_unique (h₂.tendsto_at hx)
    exact (hr.mul h₃).congr' (Eventually.of_forall fun n ↦ (oddDens_step hp n x).symm)
  · exact ge_of_tendsto (full_limit hp (oddDens_c d) hg hu) (Eventually.of_forall (odd_mass hd))

theorem square_limit {d : ℝ} (hd : 1 ≤ d) :
    ∃ (R : ℝ) (g : ℝ → ℝ), 1 ≤ R ∧ Continuous g ∧
      (∀ x ∈ Icc 0 d, 0 ≤ g x) ∧ (∀ x ∈ Icc 0 d, smooth d (smooth d g) x = R*g x) ∧
      1 ≤ ∫ x in (0:ℝ)..d, g x := by
  obtain ⟨R,g,hR,_,hg⟩ := square_limit_strong hd
  exact ⟨R,g,hR,hg⟩

/-- Existence of a strictly positive normalized eigenfunction at every
dimensionless width at least one. No compact operator theorem is assumed. -/
theorem mode_exists_strong {d : ℝ} (hd : 1 ≤ d) :
    ∃ (r : ℝ) (φ : ℝ → ℝ), Eigen d r φ ∧ (∀ n, ratio d n ≤ (2*r)^2) ∧ ∀ x ∈ Icc 0 d, 0 < φ x := by
  have hp : 0 < d := by linarith
  obtain ⟨R,g,hR,hr,hg,hn,he,hi⟩ := square_limit_strong hd
  obtain ⟨f,hf,h₀,h₁,h₂⟩ := lift_square hp hR hg hn he hi
  obtain ⟨φ,hφ,hpos⟩ := normalize_eigen hp (Real.one_le_sqrt.mpr hR) hf h₀ h₁ h₂
  refine ⟨Real.sqrt R/2,φ,hφ,?_,hpos⟩
  rw [show 2 * (Real.sqrt R / 2) = Real.sqrt R by ring, Real.sq_sqrt (by linarith : 0 ≤ R)]
  exact hr

theorem mode_exists {d : ℝ} (hd : 1 ≤ d) :
    ∃ (r : ℝ) (φ : ℝ → ℝ), Eigen d r φ ∧ ∀ x ∈ Icc 0 d, 0 < φ x := by
  obtain ⟨r,φ,h,_,hpos⟩ := mode_exists_strong hd
  exact ⟨r,φ,h,hpos⟩

#print axioms mode_exists_strong

#print axioms square_limit
#print axioms mode_exists
end
end Slit
