import HorizontalLower
import HorizontalRate
import GlobalLower
import VerticalRate
import WindowOptimization
import Vertical

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- Uniform confinement cost for the original transfer integrals. -/
theorem concrete_low :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ d : ℝ, 1 ≤ d →
      c*((n:ℝ)/d^2 + min (d^2) (n:ℝ)) ≤ excess n d := by
  obtain ⟨c,hc,he⟩ := combine_low hFloor_pos hCost_pos vLower_pos
  refine ⟨c,hc,?_⟩
  intro n hn d hd
  have ht := he n d (horizontal n d) (vertical n d) (Nat.cast_nonneg _) hd
    (horizontal_lower hd n) (vertical_lower n (by omega) hd) (horizontal_rate hd n (by omega))
  unfold excess
  simpa only [horizontal,sub_add_cancel] using ht

def totalCost := hCost + 3000000
lemma totalCost_pos : 0 < totalCost := by unfold totalCost;linarith [hCost_pos]

lemma concrete_expansion (n : ℕ) (hn : 2 ≤ n) (L d : ℝ) (hl : 0 < L)
    (hR : 16*L ≤ root4 n) (hd : 1 ≤ d) (hlo : root4 n ≤ L*d) (hhi : d ≤ L*root4 n) :
    |excess n d - profile (root4 n) d| ≤ windowCost totalCost L*root4 n := by
  have hr := root4_pos hn
  have hp : 0 < d := by linarith
  have hd' : 16 ≤ d := by
    apply le_of_mul_le_mul_left _ hl
    linarith
  have ht : (n:ℝ)/d^3 ≤ L^3*root4 n := by
    rw [div_le_iff₀ (by positivity),← root4_four n]
    calc
      _ = (root4 n)^3 * root4 n := by ring
      _ ≤ (L*d)^3 * root4 n := by gcongr
      _ = _ := by ring
  have h₁ := horizontal_rate hd n (by omega)
  have h₂ := vertical_window n hd' hr hhi
  have he : excess n d - profile (root4 n) d =
      (horizontal n d - A*((n:ℝ)/d^2)) + (vertical n d - B*d^2) := by
    unfold excess horizontal profile
    rw [root4_four]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add h₁ h₂).trans
  unfold windowCost totalCost
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hhi ht) hCost_pos.le,
    show 0 ≤ hCost*L^5*root4 n by have := hCost_pos; positivity,
    show 0 ≤ L^3*root4 n by positivity]

/-- Both quantitative conclusions, now with no spectral or transfer premises. -/
theorem concrete_rates : Rates := by
  obtain ⟨c,hc,hl⟩ := concrete_low
  apply rates_from_windows hc totalCost_pos
  intro n hn
  refine ⟨hc,totalCost_pos,fun _ hd hu ↦ narrow_floor n hn hd hu,?_,concrete_expansion n hn⟩
  intro d hd
  rw [root4_four]
  exact (sub_le_self _ totalCost_pos.le).trans (hl n hn d hd)

#print axioms concrete_low
#print axioms concrete_expansion
#print axioms concrete_rates

end
end Slit
