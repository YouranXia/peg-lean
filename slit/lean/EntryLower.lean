import LagContrast
import LagCoercive
import LagEntry
import DensityFloor

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

variable {d r : ℝ} {φ : ℝ → ℝ}

lemma Principal.lag_half (h : Principal d r φ) (j k : ℕ) :
    ((2*r)^j/(40960*d))*((2*r)^k/(40960*d))/256 ≤
      ∫ t in (0:ℝ)..1, (1/3-t^2)*lag (cutMass j d) (cutMass k d) t := by
  have hp := h.dp
  have hr := h.rp
  have ht := lag_contrast h.wide (by positivity) (by positivity) (h.mass_floor j) (h.mass_floor k)
  have hc : Continuous (lag (cutMass j d) (cutMass k d)) := lag_clip_c hp (mass_c _ _) (mass_c _ _)
  apply le_trans _ (lag_coercive hc (lag_mass_order h.wide j k))
  linarith only [ht]

theorem Principal.entry_lower (h : Principal d r φ) (j k : ℕ) :
    (2*r)^(j+k)/(256*(40960*d)^2) ≤ entry d j k := by
  have hp := h.dp
  have hr := h.rp
  let w := fun t : ℝ ↦ (1/3-t^2)*lag (cutMass j d) (cutMass k d) t
  have hc : Continuous (lag (cutMass j d) (cutMass k d)) := lag_clip_c hp (mass_c _ _) (mass_c _ _)
  have hw : Continuous w := by unfold w;fun_prop
  rw [← lag_entry hp,unit_fold hw]
  unfold w
  simp_rw [lag_flip,neg_sq]
  have he : (2*r)^(j+k)/(256*(40960*d)^2) =
      ((2*r)^j/(40960*d))*((2*r)^k/(40960*d))/256 := by rw [pow_add]; ring
  rw [he]
  exact le_add_of_le_of_nonneg (h.lag_half j k) (le_trans (by positivity) (h.lag_half k j))

#print axioms Principal.entry_lower

end
end Slit
