import OrderA.Cap
namespace OrderA
open Letter
set_option maxHeartbeats 600000

theorem edge_bacb : Cap b b [b,a,c] (0.9423) := by
  apply cap_floor
  intro x y
  let t : ℝ := 2*2*(1793/1000)^2*(292/100)^2*(0.9423)^2
  have ha : 0 < t/2 - 6 := by
    norm_num [t]
  have hd : (-2*t/2 - 32)^2 ≤
      4*(t/2-6)*(t*(1+1/2)-48) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_bcab : Cap b b [b,c,a] (0.9423) := by
  apply cap_floor
  intro x y
  let t : ℝ := 2*2*(292/100)^2*(1793/1000)^2*(0.9423)^2
  have ha : 0 < t/2 - 27 := by
    norm_num [t]
  have hd : (-2*t/2 - 14)^2 ≤
      4*(t/2-27)*(t*(1+1/2)-3) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_bbacb : Cap b b [b,b,a,c] (0.9251) := by
  apply cap_floor
  intro x y
  let t : ℝ := 2*2*2^2*(1793/1000)^2*(292/100)^2*(0.9251)^2
  have ha : 0 < t/2 - 24 := by
    norm_num [t]
  have hd : (-2*t/2 - 128)^2 ≤
      4*(t/2-24)*(t*(1+1/2)-176) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_bcabb : Cap b b [b,c,a,b] (0.9251) := by
  apply cap_floor
  intro x y
  let t : ℝ := 2*2*(292/100)^2*(1793/1000)^2*2^2*(0.9251)^2
  have ha : 0 < t/2 - 44 := by
    norm_num [t]
  have hd : (-2*t/2 - 136)^2 ≤
      4*(t/2-44)*(t*(1+1/2)-108) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_bbcab : Cap b b [b,b,c,a] (0.9251) := by
  apply cap_floor
  intro x y
  let t : ℝ := 2*2*2^2*(292/100)^2*(1793/1000)^2*(0.9251)^2
  have ha : 0 < t/2 - 99 := by
    norm_num [t]
  have hd : (-2*t/2 - 62)^2 ≤
      4*(t/2-99)*(t*(1+1/2)-11) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_bacbb : Cap b b [b,a,c,b] (0.9251) := by
  apply cap_floor
  intro x y
  let t : ℝ := 2*2*(1793/1000)^2*(292/100)^2*2^2*(0.9251)^2
  have ha : 0 < t/2 - 86 := by
    norm_num [t]
  have hd : (-2*t/2 - 88)^2 ≤
      4*(t/2-86)*(t*(1+1/2)-24) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_bbab : Cap b b [b,b,a] (0.9423) := by
  apply cap_floor
  intro x y
  let t : ℝ := 2*2*2^2*(1793/1000)^2*(0.9423)^2
  have ha : 0 < t/2 - 11 := by
    norm_num [t]
  have hd : (-2*t/2 - 10)^2 ≤
      4*(t/2-11)*(t*(1+1/2)-3) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_babb : Cap b b [b,a,b] (0.9423) := by
  apply cap_floor
  intro x y
  let t : ℝ := 2*2*(1793/1000)^2*2^2*(0.9423)^2
  have ha : 0 < t/2 - 6 := by
    norm_num [t]
  have hd : (-2*t/2 - 16)^2 ≤
      4*(t/2-6)*(t*(1+1/2)-12) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_bbcb : Cap b b [b,b,c] (0.9334) := by
  apply cap_floor
  intro x y
  let t : ℝ := 2*2*2^2*(292/100)^2*(0.9334)^2
  have ha : 0 < t/2 - 11 := by
    norm_num [t]
  have hd : (-2*t/2 - 40)^2 ≤
      4*(t/2-11)*(t*(1+1/2)-48) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_bcbb : Cap b b [b,c,b] (0.9334) := by
  apply cap_floor
  intro x y
  let t : ℝ := 2*2*(292/100)^2*2^2*(0.9334)^2
  have ha : 0 < t/2 - 27 := by
    norm_num [t]
  have hd : (-2*t/2 - 28)^2 ≤
      4*(t/2-27)*(t*(1+1/2)-12) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]
end OrderA
