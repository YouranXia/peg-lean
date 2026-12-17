import OrderA.TraceA
import OrderA.Optimize
import OrderA.Words
import OrderA.ClosedPath
import OrderA.Balance
import OrderA.Value

namespace OrderA
open Letter
theorem Z_next (r s : ℕ) (hr : 2 ≤ r) (hs : 1 ≤ s) :
    Z (nextW r s) = scale r s * target r s := by
  have h1 : 1 + (r-1) = r := by omega
  have h2 : 1 + (s-1) = s := by omega
  have hb := next_shape 1 (r-1) s (.inl rfl) hs
  rw [h1] at hb
  rw [← brace_Z hb, Z_opposite, h2]
  have hu := yy_mul 1 (s-1)
  rw [yy_one,one_mul,h2] at hu
  rw [yy_one,hu,mul_one,even_value,h1]

theorem equal_radius {r s : ℕ} {w v : Word}
    (hw : Counts r s w) (hv : Counts r s v) (hz : Z w = Z v) : rho w = rho v := by
  unfold Z at hz
  unfold rho rad
  rw [hz,det_eq r s w hw,det_eq r s v hv]

theorem under_loses (r s : ℕ) (hr : 2 ≤ r) (hs : 1 ≤ s) (w : Word)
    (hc : Counts r s w) (h : Under w (hurdle s)) : rho w < rho (nextW r s) := by
  obtain ⟨v,i,t,hrot,ht,he,hcap⟩ := h
  have hv := rot_counts hrot hc
  have hne : v ≠ [] := by
    intro hnil
    have hh := hv.1
    rw [hnil,List.count_nil] at hh
    omega
  rw [equal_radius hc hv (rot_Z hrot)]
  exact (cap_closed hv hne ht hcap).trans_lt
    ((mul_lt_mul_of_pos_right he (scale_pos r s)).trans
      (next_lower r s hr hs _ (next_counts r s hr hs) (Z_next r s hr hs)))

theorem gap (r s : ℕ) (hr : 2 ≤ r) (hs : 1 ≤ s) :
    0 < Z (champ r s) - Z (nextW r s) ∧
    Z (champ r s) - Z (nextW r s) =
      (5 * (2:ℝ)^s - 8 * (-1:ℝ)^s) / 6 * U (r-1) := by
  rw [Z_champ,Z_next r s hr hs]
  exact exact_gap r s hr hs
end OrderA
