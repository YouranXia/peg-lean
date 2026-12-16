import WindowBounds
import Result

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

open Filter Topology
lemma narrow_floor (n : ℕ) (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    (root4 n)^4/6 ≤ excess n d := by
  unfold excess
  rw [root4_four]
  cases n with
  | zero => omega
  | succ m =>
    rw [objective_narrow m hd hd1, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_left (show d^2 ≤ 1 by nlinarith)
      (Nat.cast_nonneg (α := ℝ) m)]

lemma root4_pos {n : ℕ} (hn : 2 ≤ n) : 0 < root4 n := by
  have ht : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  unfold root4
  positivity

theorem rates_from_windows {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hw : ∀ n : ℕ, 2 ≤ n → WindowData (excess n) (root4 n) c K) : Rates := by
  obtain ⟨R,P,hP,ho⟩ := optimize_slit hc hK
  refine ⟨P,hP,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ), root4_large.eventually (eventually_ge_atTop R)]
    with n hn hr
  intro d hd
  have ht := ho (root4 n) hr (excess n) (hw n hn) d hd.1
    (fun x hx ↦ sub_le_sub (hd.2 x hx) le_rfl)
  simpa only [excess,floorVal,root4_sq] using ht

#print axioms rates_from_windows

end
end Slit
