import TriangleIntegral

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Slicing the unit triangle first by the sum of the coordinates, then by the first. -/
private lemma triangle_swap {F : ℝ → ℝ → ℝ} (hf : Continuous F.uncurry) :
    (∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..s, F u (s - u)) =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), F u v := by
  let D := {p : ℝ × ℝ | p.2 ≤ p.1}
  let G := fun p : ℝ × ℝ ↦ F p.2 (p.1 - p.2)
  let K := fun s u : ℝ ↦ D.indicator G (s, u)
  have hD : MeasurableSet D := (isClosed_le continuous_snd continuous_fst).measurableSet
  have hG : Continuous G := hf.comp (continuous_snd.prodMk (continuous_fst.sub continuous_snd))
  have hi : Integrable K.uncurry
      ((volume.restrict (Icc 0 1)).prod (volume.restrict (Icc 0 1))) := by
    rw [Measure.prod_restrict]
    exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).indicator hD
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  apply Eq.trans _ ((integral_integral_swap hi).trans _)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    have hk : K s = (Iic s).indicator (fun u ↦ F u (s - u)) := by
      funext u
      simp only [K, D, G, indicator, mem_setOf_eq, mem_Iic]
    have hcut : Icc 0 1 ∩ Iic s = Icc 0 s := by
      ext u
      exact ⟨fun hu ↦ ⟨hu.1.1, hu.2⟩, fun hu ↦ ⟨⟨hu.1, hu.2.trans hs.2⟩, hu.2⟩⟩
    dsimp only
    rw [hk, setIntegral_indicator measurableSet_Iic, hcut,
      intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    have hk : (fun s ↦ K s u) = (Ici u).indicator (fun s ↦ F u (s - u)) := by
      funext s
      simp only [K, D, G, indicator, mem_setOf_eq, mem_Ici]
    have hcut : Icc 0 1 ∩ Ici u = Icc u 1 := by
      ext s
      exact ⟨fun hs ↦ ⟨hs.2, hs.1.2⟩, fun hs ↦ ⟨⟨hu.1.trans hs.1, hs.2⟩, hs.1⟩⟩
    dsimp only
    rw [hk, setIntegral_indicator measurableSet_Ici, hcut, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hu.2, intervalIntegral.integral_comp_sub_right (F u) u,
      sub_self]

/-- Nonnegative mixed differences bound the signed quadratic moment by a square integral. -/
theorem triangle_compare {E : ℝ → ℝ} (hc : Continuous E) (he : ∀ t, E (-t) = E t)
    (hp : ∀ u v, 0 ≤ triDiff E u v) :
    0 ≤ (∫ t in (0 : ℝ)..1, (3 / 5 - t ^ 2) * E t) ∧
      (∫ t in (0 : ℝ)..1, (3 / 5 - t ^ 2) * E t) ≤
        ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, triDiff E u v := by
  have hf : Continuous (triDiff E).uncurry := by
    unfold Function.uncurry triDiff
    fun_prop
  let A := fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, triDiff E u (s - u)
  have ha : Continuous A :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun s u ↦ triDiff E u (s - u)) (μ := volume) (a₀ := 0)
      (hf.comp (continuous_snd.prodMk (continuous_fst.sub continuous_snd))) continuous_id
  have hn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ A s :=
    intervalIntegral.integral_nonneg hs fun u _ ↦ hp u (s - u)
  rw [← triangle_integral hc he]
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      mul_nonneg (mul_nonneg (by norm_num) hs.1) (hn s hs.1)
  · apply le_trans (b := ∫ s in (0 : ℝ)..1, A s)
    · apply intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (Continuous.mul (by fun_prop) ha) _ _)
        (ha.intervalIntegrable _ _)
      intro s hs
      exact mul_le_of_le_one_left (hn s hs.1) (by linarith [hs.2])
    · unfold A
      rw [triangle_swap hf]
      have hcont (b : ℝ → ℝ) (hb : Continuous b) :
          Continuous (fun u ↦ ∫ v in (0 : ℝ)..b u, triDiff E u v) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf hb
      apply intervalIntegral.integral_mono_on zero_le_one
        ((hcont (fun u ↦ 1 - u) (by fun_prop)).intervalIntegrable _ _)
        ((hcont (fun _ ↦ 1) continuous_const).intervalIntegrable _ _)
      intro u hu
      exact intervalIntegral.integral_mono_interval le_rfl (sub_nonneg.mpr hu.2)
        (sub_le_self _ hu.1) (ae_of_all _ (hp u)) ((hf.uncurry_left u).intervalIntegrable _ _)

#print axioms triangle_compare
end
end Slit
