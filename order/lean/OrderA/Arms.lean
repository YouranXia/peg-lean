import OrderA.Cap
namespace OrderA
open Letter
set_option maxHeartbeats 600000

theorem edge_bac : Cap b c [b,a] (0.9667) := by
  apply cap_floor
  intro x y
  let t : ℝ := 2*(292/100)*(1793/1000)^2*(0.9667)^2
  have ha : 0 < t/4 - 3 := by
    norm_num [t]
  have hd : (-2*t/4 - 2)^2 ≤
      4*(t/4-3)*(t*(1+1/4)-1) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_cab : Cap c b [c,a] (0.9667) := by
  apply cap_floor
  intro x y
  let t : ℝ := (292/100)*2*(1793/1000)^2*(0.9667)^2
  have ha : 0 < t/2 - 5 := by
    norm_num [t]
  have hd : (-2*t/2 - 2)^2 ≤
      4*(t/2-5)*(t*(1+1/2)-1) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_bca : Cap b a [b,c] (0.9721) := by
  apply cap_floor
  intro x y
  let t : ℝ := 2*(1793/1000)*(292/100)^2*(0.9721)^2
  have ha : 0 < t/1 - 3 := by
    norm_num [t]
  have hd : (-2*t/1 - 8)^2 ≤
      4*(t/1-3)*(t*(1+1/1)-16) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_acb : Cap a b [a,c] (0.9721) := by
  apply cap_floor
  intro x y
  let t : ℝ := (1793/1000)*2*(292/100)^2*(0.9721)^2
  have ha : 0 < t/2 - 2 := by
    norm_num [t]
  have hd : (-2*t/2 - 8)^2 ≤
      4*(t/2-2)*(t*(1+1/2)-16) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_bbac : Cap b c [b,b,a] (0.9483) := by
  apply cap_floor
  intro x y
  let t : ℝ := 2*(292/100)*2^2*(1793/1000)^2*(0.9483)^2
  have ha : 0 < t/4 - 11 := by
    norm_num [t]
  have hd : (-2*t/4 - 10)^2 ≤
      4*(t/4-11)*(t*(1+1/4)-3) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_cabb : Cap c b [c,a,b] (0.9483) := by
  apply cap_floor
  intro x y
  let t : ℝ := (292/100)*2*(1793/1000)^2*2^2*(0.9483)^2
  have ha : 0 < t/2 - 8 := by
    norm_num [t]
  have hd : (-2*t/2 - 24)^2 ≤
      4*(t/2-8)*(t*(1+1/2)-20) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_bbca : Cap b a [b,b,c] (0.9433) := by
  apply cap_floor
  intro x y
  let t : ℝ := 2*(1793/1000)*2^2*(292/100)^2*(0.9433)^2
  have ha : 0 < t/1 - 11 := by
    norm_num [t]
  have hd : (-2*t/1 - 40)^2 ≤
      4*(t/1-11)*(t*(1+1/1)-48) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_acbb : Cap a b [a,c,b] (0.9433) := by
  apply cap_floor
  intro x y
  let t : ℝ := (1793/1000)*2*(292/100)^2*2^2*(0.9433)^2
  have ha : 0 < t/2 - 26 := by
    norm_num [t]
  have hd : (-2*t/2 - 24)^2 ≤
      4*(t/2-26)*(t*(1+1/2)-8) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]
end OrderA
