import OrderA.Balance
import OrderA.Value
import Mathlib.Tactic.IntervalCases
namespace OrderA
open Letter Kind

theorem four_or_more (x : Block) (xs : List Block) (s : ℕ) (hs : 1 ≤ s)
    (hb : (flat (x::xs)).count b = s) (hl : 3 ≤ xs.length) (hc : ChainTo x x xs) :
    Under (flat (x::xs)) (hurdle s) := by
  by_cases h : s ≤ 3
  · have H := cap_rate x x xs hc 0.903 1.055 (by norm_num) (by norm_num) (by norm_num)
    rw [hb] at H
    refine under_self H (by positivity) ?_
    have he := pow_le_pow_of_le_one (show (0:ℝ) ≤ 0.903 by norm_num)
      (by norm_num) (show 4 ≤ xs.length+1 by omega)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (by positivity))
    interval_cases s <;> norm_num [hurdle]
  · have H := cap_rate x x xs hc 0.9524 1 (by norm_num) (by norm_num) (by norm_num)
    rw [one_pow,mul_one] at H
    refine under_self H (by positivity) ?_
    apply lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show 4 ≤ xs.length+1 by omega))
    unfold hurdle
    split_ifs <;> first | omega | norm_num

theorem two_contacts (x y z : Block) (hb : Balanced x y z) (hxy : Link x y) (hyz : Link y z)
    (hx : x.g = 0) (hy : y.g = 0) : fee x * fee y ≤ 0.766 := by
  have e := hxy hx
  have f := hyz hy
  rw [fee,if_pos hx,fee,if_pos hy]
  unfold Balanced at hb
  unfold Block.first Block.last at e f
  generalize x.k = i, y.k = j, z.k = k at *
  cases i <;> cases j <;> cases k <;> simp [spin] at e f hb <;> norm_num [zeroFee]

theorem single_contact (x y z : Block) (s : ℕ) (hx : x.g = 0)
    (hy : 1 ≤ y.g) (hz : 1 ≤ z.g) (he : x.g + y.g + z.g = s) :
    fee x * fee y * fee z < hurdle s := by
  have ha := fee_zero x hx
  have hc := fee_le y
  have hd := fee_le z
  have hx' := fee0 x
  have hy' := fee0 y
  have hz' := fee0 z
  by_cases hs : s = 3
  · rw [hs]
    rcases (show y.g = 2 ∨ z.g = 2 by omega) with h|h
    · have he' : fee y = 0.9435 := by norm_num [fee,h]
      rw [he']
      calc
        _ ≤ (0.903:ℝ)*0.9435*0.9524 := by gcongr
        _ < _ := by norm_num [hurdle]
    · have he' : fee z = 0.9435 := by norm_num [fee,h]
      rw [he']
      calc
        _ ≤ (0.903:ℝ)*0.9524*0.9435 := by gcongr
        _ < _ := by norm_num [hurdle]
  calc
    _ ≤ (0.903:ℝ)*0.9524*0.9524 := by gcongr
    _ < _ := by
      unfold hurdle
      split_ifs <;> first | omega | norm_num

theorem triple_contact (x y z : Block) (s : ℕ) (hs : 1 ≤ s) (hb : Balanced x y z)
    (hxy : Link x y) (hyz : Link y z) (hzx : Link z x) (he : x.g + y.g + z.g = s)
    (hc : x.g = 0 ∨ y.g = 0 ∨ z.g = 0) : Under (flat [x,y,z]) (hurdle s) := by
  have H := ((cap_payment x y hxy).trans (cap_payment y z hyz)).trans (cap_payment z x hzx)
  have hf : (x.word ++ y.word) ++ z.word = flat [x,y,z] := by simp [flat]
  rw [hf] at H
  have hx := fee0 x
  have hy := fee0 y
  have hz := fee0 z
  refine under_self H (by positivity) ?_
  have small {u v w : Block} (h : fee u * fee v ≤ 0.766) :
      fee u * fee v * fee w < hurdle s := by
    have hu := fee0 u
    have hv := fee0 v
    have hw := fee0 w
    have hn := fee_le w
    calc
      _ ≤ (0.766:ℝ) * 0.9524 := by gcongr
      _ < _ := by unfold hurdle; split_ifs <;> norm_num
  by_cases h : x.g = 0
  · by_cases j : y.g = 0
    · exact small (two_contacts _ _ _ hb hxy hyz h j)
    by_cases k : z.g = 0
    · rw [mul_comm _ (fee z), ← mul_assoc]
      exact small (two_contacts _ _ _ hb.rot.rot hzx hxy k h)
    exact single_contact x y z s h (by omega) (by omega) he
  by_cases j : y.g = 0
  · rw [mul_assoc,mul_comm (fee x)]
    by_cases k : z.g = 0
    · exact small (two_contacts _ _ _ hb.rot hyz hzx j k)
    exact single_contact y z x s j (by omega) (by omega) (by omega)
  rw [mul_comm _ (fee z), ← mul_assoc]
  exact single_contact z x y s (by omega) (by omega) (by omega) (by omega)
end OrderA
