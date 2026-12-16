import Iterate

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

open Filter Topology

/-- The integral error is uniformly small over all subintervals of the slit. -/
private lemma subinterval_error {d : ℝ} (hd : 0 < d) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (h : TendstoUniformlyOn f g atTop (Icc 0 d)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ d →
      dist (∫ x in a..b, g x) (∫ x in a..b, f n x) < ε := by
  have hp : 0 < ε / (d + 1) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ hp] with n hn
  intro a b ha hab hb
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
    ((hf n).intervalIntegrable _ _)]
  calc
    _ ≤ ε / (d + 1) * |b - a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le hab] at hx
      rw [← dist_eq_norm]
      exact (hn x ⟨ha.trans hx.1.le, hx.2.trans hb⟩).le
    _ < ε / (d + 1) * (d + 1) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact mul_lt_mul_of_pos_left (by linarith) hp
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-- The moving interval integral preserves uniform convergence on the slit. -/
lemma smooth_limit {d : ℝ} (hd : 0 < d) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (h : TendstoUniformlyOn f g atTop (Icc 0 d)) :
    TendstoUniformlyOn (fun n ↦ smooth d (f n)) (smooth d g) atTop (Icc 0 d) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [subinterval_error hd hf hg h hε] with n hn
  intro x hx
  obtain ⟨hab, ha, hb⟩ := valid hd hx
  exact hn (lo x) (hi d x) ha hab.le hb

/-- Uniform convergence on the slit implies convergence of the full integrals. -/
lemma full_limit {d : ℝ} (hd : 0 < d) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (h : TendstoUniformlyOn f g atTop (Icc 0 d)) :
    Tendsto (fun n ↦ ∫ x in (0 : ℝ)..d, f n x) atTop (𝓝 (∫ x in (0 : ℝ)..d, g x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [subinterval_error hd hf hg h hε] with n hn
  rw [dist_comm]
  exact hn 0 d le_rfl hd.le le_rfl

#print axioms smooth_limit
#print axioms full_limit
end
end Slit
