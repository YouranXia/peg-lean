import OrderA.Cap
namespace OrderA
open Letter
set_option maxHeartbeats 600000

theorem edge_aa : Cap a a [a] (0.903) := by
  apply cap_floor
  intro x y
  let t : ℝ := (1793/1000)*(1793/1000)*(0.903)^2
  have ha : 0 < t/1 - 1 := by
    norm_num [t]
  have hd : (-2*t/1 - 0)^2 ≤
      4*(t/1-1)*(t*(1+1/1)-1) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_cc : Cap c c [c] (0.878) := by
  apply cap_floor
  intro x y
  let t : ℝ := (292/100)*(292/100)*(0.878)^2
  have ha : 0 < t/4 - 1 := by
    norm_num [t]
  have hd : (-2*t/4 - 0)^2 ≤
      4*(t/4-1)*(t*(1+1/4)-4) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_caa : Cap c a [c,a] (0.869) := by
  apply cap_floor
  intro x y
  let t : ℝ := (292/100)*(1793/1000)*(1793/1000)^2*(0.869)^2
  have ha : 0 < t/1 - 5 := by
    norm_num [t]
  have hd : (-2*t/1 - 2)^2 ≤
      4*(t/1-5)*(t*(1+1/1)-1) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_acc : Cap a c [a,c] (0.847) := by
  apply cap_floor
  intro x y
  let t : ℝ := (1793/1000)*(292/100)*(292/100)^2*(0.847)^2
  have ha : 0 < t/4 - 2 := by
    norm_num [t]
  have hd : (-2*t/4 - 8)^2 ≤
      4*(t/4-2)*(t*(1+1/4)-16) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_abc : Cap a c [a,b] (0.903) := by
  apply cap_floor
  intro x y
  let t : ℝ := (1793/1000)*(292/100)*2^2*(0.903)^2
  have ha : 0 < t/4 - 2 := by
    norm_num [t]
  have hd : (-2*t/4 - 4)^2 ≤
      4*(t/4-2)*(t*(1+1/4)-4) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_cba : Cap c a [c,b] (0.903) := by
  apply cap_floor
  intro x y
  let t : ℝ := (292/100)*(1793/1000)*2^2*(0.903)^2
  have ha : 0 < t/1 - 5 := by
    norm_num [t]
  have hd : (-2*t/1 - 4)^2 ≤
      4*(t/1-5)*(t*(1+1/1)-4) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_abb : Cap a b [a,b] (0.9667) := by
  apply cap_floor
  intro x y
  let t : ℝ := (1793/1000)*2*2^2*(0.9667)^2
  have ha : 0 < t/2 - 2 := by
    norm_num [t]
  have hd : (-2*t/2 - 4)^2 ≤
      4*(t/2-2)*(t*(1+1/2)-4) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_cbb : Cap c b [c,b] (0.9667) := by
  apply cap_floor
  intro x y
  let t : ℝ := (292/100)*2*2^2*(0.9667)^2
  have ha : 0 < t/2 - 5 := by
    norm_num [t]
  have hd : (-2*t/2 - 4)^2 ≤
      4*(t/2-5)*(t*(1+1/2)-4) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]
end OrderA
