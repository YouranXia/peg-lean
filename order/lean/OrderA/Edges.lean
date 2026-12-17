import OrderA.Cap
namespace OrderA
open Letter
set_option maxHeartbeats 600000

theorem edge_ac : Cap a c [a] (1) := by
  apply cap_edge
  intro x y
  rw [m_ac]
  let t : ℝ := lam
  have ha : 0 < t/4 - 1 := by
    dsimp [t,lam]; linarith [p_lo]
  have hd : (-2*t/4 - 0)^2 ≤
      4*(t/4-1)*(t*(1+1/4)-1) := by
    dsimp [t,lam]; nlinarith only [p_sq]
  have h := quad _ _ _ x y ha hd
  simp only [q, applyW, mass, List.map_nil, List.prod_nil]
  dsimp [t] at h
  linarith only [h]

theorem edge_ca : Cap c a [c] (1) := by
  apply cap_edge
  intro x y
  rw [mul_comm (m c), m_ac]
  let t : ℝ := lam
  have ha : 0 < t/1 - 1 := by
    dsimp [t,lam]; linarith [p_lo]
  have hd : (-2*t/1 - 0)^2 ≤
      4*(t/1-1)*(t*(1+1/1)-4) := by
    dsimp [t,lam]; nlinarith only [p_sq]
  have h := quad _ _ _ x y ha hd
  simp only [q, applyW, mass, List.map_nil, List.prod_nil]
  dsimp [t] at h
  linarith only [h]

theorem edge_bb : Cap b b [b] (1) := by
  apply cap_edge
  intro x y
  let t : ℝ := 4
  have ha : 0 < t/2 - 1 := by
    norm_num [t]
  have hd : (-2*t/2 - 0)^2 ≤
      4*(t/2-1)*(t*(1+1/2)-2) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_ab : Cap a b [a] (0.9759) := by
  apply cap_floor
  intro x y
  let t : ℝ := (1793/1000)*2*(0.9759)^2
  have ha : 0 < t/2 - 1 := by
    norm_num [t]
  have hd : (-2*t/2 - 0)^2 ≤
      4*(t/2-1)*(t*(1+1/2)-1) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_ba : Cap b a [b] (0.9759) := by
  apply cap_floor
  intro x y
  let t : ℝ := 2*(1793/1000)*(0.9759)^2
  have ha : 0 < t/1 - 1 := by
    norm_num [t]
  have hd : (-2*t/1 - 0)^2 ≤
      4*(t/1-1)*(t*(1+1/1)-2) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_bc : Cap b c [b] (0.9759) := by
  apply cap_floor
  intro x y
  let t : ℝ := 2*(292/100)*(0.9759)^2
  have ha : 0 < t/4 - 1 := by
    norm_num [t]
  have hd : (-2*t/4 - 0)^2 ≤
      4*(t/4-1)*(t*(1+1/4)-2) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]

theorem edge_cb : Cap c b [c] (0.9759) := by
  apply cap_floor
  intro x y
  let t : ℝ := (292/100)*2*(0.9759)^2
  have ha : 0 < t/2 - 1 := by
    norm_num [t]
  have hd : (-2*t/2 - 0)^2 ≤
      4*(t/2-1)*(t*(1+1/2)-4) := by
    norm_num [t]
  have h := quad _ _ _ x y ha hd
  norm_num [q, applyW, low, mass, m]
  dsimp [t] at h
  linarith only [h]
end OrderA
