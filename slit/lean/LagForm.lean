import BoxQuadratic
import LagEntry

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

variable {d r : ℝ}

lemma lag_zero (hd : 0 < d) (j k : ℕ) :
    lag (cutMass j d) (cutMass k d) 0 = denom (j+k) d := by
  rw [← mass_pair hd j k,intervalIntegral.integral_of_le hd.le,
    ← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc,lag]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    by_cases hx : x ∈ Icc 0 d <;> simp [cutMass,hx]

lemma lag_density (d r : ℝ) (j k : ℕ) (t : ℝ) :
    lag (clip d (density d r j)) (clip d (density d r k)) t =
      lag (cutMass j d) (cutMass k d) t / (2*r)^(j+k) := by
  rw [lag,lag,← integral_div,pow_add]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    have he (m : ℕ) (y : ℝ) : clip d (density d r m) y = cutMass m d y/(2*r)^m := by
      by_cases hy : y ∈ Icc 0 d <;> simp [clip,density,cutMass,hy]
    dsimp only
    rw [he,he,div_mul_div_comm]

lemma work_density (d r : ℝ) (j k : ℕ) :
    workForm d (density d r j) (density d r k) =
      workForm d (mass j d) (mass k d)/(2*r)^(j+k) := by
  unfold workForm
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [lag_density,lag_density,← sub_div,← mul_div_assoc]
  rfl

lemma lag_split (hd : 0 < d) (j k : ℕ) :
    workForm d (mass j d) (mass k d) + workForm d (mass k d) (mass j d) =
      ∫ t in (-1:ℝ)..1, (3/5-t^2) * (denom (j+k) d - lag (cutMass j d) (cutMass k d) t) := by
  have hc : Continuous (lag (cutMass j d) (cutMass k d)) := lag_clip_c hd (mass_c j d) (mass_c k d)
  let p := fun t : ℝ ↦ (3/5-t^2)*(denom (j+k) d - lag (cutMass j d) (cutMass k d) t)
  have hp : Continuous p := by unfold p;fun_prop
  rw [unit_fold hp]
  unfold p workForm
  change (∫ t in (0:ℝ)..1, (3/5-t^2)*(lag (cutMass j d) (cutMass k d) 0 -
    lag (cutMass j d) (cutMass k d) t)) +
    (∫ t in (0:ℝ)..1, (3/5-t^2)*(lag (cutMass k d) (cutMass j d) 0 -
    lag (cutMass k d) (cutMass j d) t)) = _
  simp_rw [lag_zero hd j k,lag_zero hd k j,lag_flip,neg_sq,Nat.add_comm k j]

lemma signed_step_zero : (∫ t in (-1:ℝ)..1, 1/3-t^2) = 0 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_const,smul_eq_mul,integral_pow]
  norm_num

theorem work_raw (hd : 0 < d) (j k : ℕ) :
    workForm d (mass j d) (mass k d) + workForm d (mass k d) (mass j d) =
      4/15*(2*denom (j+k) d - denom (j+k+1) d) - entry d j k := by
  rw [lag_split hd]
  let C := lag (cutMass j d) (cutMass k d)
  have hc : Continuous C := lag_clip_c hd (mass_c j d) (mass_c k d)
  let a := denom (j+k) d
  calc
    _ = ∫ t in (-1:ℝ)..1, (4/15*(a-C t) + (1/3-t^2)*a) - (1/3-t^2)*C t := by
      apply intervalIntegral.integral_congr
      intro x _
      change (3/5-x^2)*(a-C x) = _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop)
        (by apply Continuous.intervalIntegrable;fun_prop),
        intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop)
        (by apply Continuous.intervalIntegrable;fun_prop),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
        intervalIntegral.integral_const,smul_eq_mul,signed_step_zero]
      unfold a C
      rw [lag_mass hd,lag_entry hd]
      ring

theorem work_scaled (hd : 0 < d) (r : ℝ) (j k : ℕ) :
    workForm d (density d r j) (density d r k) + workForm d (density d r k) (density d r j) =
      (4/15*(2*denom (j+k) d - denom (j+k+1) d) - entry d j k)/(2*r)^(j+k) := by
  rw [work_density,work_density,Nat.add_comm k j,← add_div,work_raw hd]

#print axioms work_scaled

end
end Slit
