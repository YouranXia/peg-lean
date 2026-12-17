import OrderA.Scalar
namespace OrderA

/-- Bounds used for the two eigenvalues and their ratio. -/
private theorem root_bounds : p^2 = 5 ∧ 11/5 < p ∧ p < 9/4 ∧ 0 < al ∧ al < 1 := by
  have h : p^2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ p := Real.sqrt_nonneg 5
  have h₁ : 11/5 < p := by nlinarith
  have h₂ : p < 9/4 := by nlinarith
  refine ⟨h, h₁, h₂, ?_, ?_⟩ <;> unfold al <;> linarith

/-- The signed gap parameter stays in the same interval under multiplication by -1/2. -/
private theorem gap_bounds (n : ℕ) (hn : 1 ≤ n) : -1/2 ≤ yy n ∧ yy n ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero => norm_num [yy]
  | succ m ih =>
    have h : yy (m.succ.succ) = yy (m.succ) * (-1/2) := by
      unfold yy
      rw [pow_succ _ m.succ, mul_assoc]
    rw [h]
    have h' := ih (by omega)
    constructor <;> linarith [h'.1, h'.2]

/-- Value at the endpoint split. -/
theorem even_value (j s : ℕ) :
    evenT 1 j (uu s) (25+16*uu s) = target (1+j) s := by
  have hp := root_bounds.1
  have hp₃ : p^3 = 5*p := by rw [pow_succ, hp]
  unfold evenT av dv target
  rw [show 1+j-1 = j by omega, pow_one]
  generalize al^j = x
  unfold lam mu al
  ring_nf
  simp only [hp, hp₃]
  ring

/-- For positive even blocks, both sources of loss vanish only at the stated endpoints. -/
theorem even_opt (i j s : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hs : 1 ≤ s) (z : ℝ)
    (hz : z ≤ 25 + 16*uu s) :
    evenT i j (uu s) z ≤ target (i+j) s ∧
    (target (i+j) s ≤ evenT i j (uu s) z → z = 25+16*uu s ∧ (i = 1 ∨ j = 1)) := by
  obtain ⟨hp, _, _, ha, hb⟩ := root_bounds
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [show a.succ + b.succ = 1 + (a+b+1) by omega, ← even_value]
  have hc : 0 < (1/24 - uu s/60)*al := by
    have he : uu s = -2 * yy s := by unfold uu yy; ring
    exact mul_pos (by linarith [(gap_bounds s hs).1]) ha
  have hpow (m : ℕ) : 0 ≤ 1-al^m := sub_nonneg.mpr (pow_le_one₀ ha.le hb.le)
  have hstrict (m : ℕ) (hm : m ≠ 0) : 0 < 1-al^m :=
    sub_pos.mpr (pow_lt_one₀ ha.le hb hm)
  have hd : 0 < (1-al^a.succ)*(1-al^b.succ)/360 :=
    div_pos (mul_pos (hstrict _ (by omega)) (hstrict _ (by omega))) (by norm_num)
  have diff : evenT 1 (a+b+1) (uu s) (25+16*uu s) - evenT a.succ b.succ (uu s) z =
      (1/24 - uu s/60)*al*(1-al^a)*(1-al^b) +
      (25+16*uu s-z)*((1-al^a.succ)*(1-al^b.succ)/360) := by
    unfold evenT av dv lam mu
    rw [pow_one, pow_succ al (a+b), pow_add, pow_succ al a, pow_succ al b]
    generalize al^a = x
    generalize al^b = y
    ring_nf
    simp only [hp]
    ring
  have h₁ := mul_nonneg (mul_nonneg hc.le (hpow a)) (hpow b)
  have h₂ := mul_nonneg (sub_nonneg.mpr hz) hd.le
  refine ⟨by linarith only [diff, h₁, h₂], fun ht ↦ ⟨?_, ?_⟩⟩
  · by_contra hn
    have hpos := mul_pos (sub_pos.mpr (lt_of_le_of_ne hz hn)) hd
    linarith only [diff, ht, h₁, hpos]
  · by_contra hn
    have hpos := mul_pos (mul_pos hc (hstrict a (by omega))) (hstrict b (by omega))
    linarith only [diff, ht, h₂, hpos]

/-- Odd blocks lose strictly for every pair of positive gaps. -/
theorem odd_lt (i j g h : ℕ) (hg : 1 ≤ g) (hh : 1 ≤ h) :
    oddT i j (uu (g+h)) (-2*(yy g+yy h)) < target (i+j+1) (g+h) := by
  obtain ⟨hp, hp₁, hp₂, ha, hb⟩ := root_bounds
  obtain ⟨hg₁, hg₂⟩ := gap_bounds g hg
  obtain ⟨hh₁, hh₂⟩ := gap_bounds h hh
  let u := uu (g+h)
  let d := 1+4*u+2*(yy g+yy h)
  let k := fun n : ℕ ↦ (2-(3-p)*al^n)/12
  have hu : u = yy g * yy h := by
    unfold u uu yy
    rw [pow_add]
    ring
  have hg₃ : 0 ≤ 1+2*yy g := by linarith
  have hh₃ : 0 ≤ 1+2*yy h := by linarith
  have h₁ := mul_nonneg hg₃ (sub_nonneg.mpr hh₂)
  have h₂ := mul_nonneg hh₃ (sub_nonneg.mpr hg₂)
  have hd : 0 ≤ d := by
    unfold d
    linarith only [hu, mul_nonneg hg₃ hh₃]
  have hd' : 0 ≤ d - (12*u-3) := by
    unfold d
    linarith only [hu, h₁, h₂]
  have hu₁ : -1/2 ≤ u := by
    linarith only [hu, mul_nonneg hg₃ hh₃,
      mul_nonneg (sub_nonneg.mpr hg₂) (sub_nonneg.mpr hh₂)]
  have hu₂ : u ≤ 1 := by
    linarith only [hu, h₁, h₂, mul_nonneg (sub_nonneg.mpr hg₂) (sub_nonneg.mpr hh₂)]
  have hpow (m : ℕ) : 0 ≤ 1-al^m := sub_nonneg.mpr (pow_le_one₀ ha.le hb.le)
  have hk (m : ℕ) : 1/10 ≤ k m := by
    unfold k
    linarith only [hp₁, mul_nonneg (by linarith : 0 ≤ 3-p) (hpow m)]
  have hk' : 0 ≤ k i * k j - p/720 := by
    have hki : 0 ≤ k i := by linarith only [hk i]
    linarith only [hp₂, mul_le_mul (hk i) (hk j) (by norm_num) hki]
  have hA : 0 < (3-p)/48 - p*u/60 + d*(k i*k j) := by
    linarith only [hp₂, mul_nonneg hd hk', mul_nonneg (by linarith : 0 ≤ p) hd']
  have hB : 0 ≤ ((3-p)/48 + (7*p-15)/120*u)*(al^i*al^j) := by
    refine mul_nonneg ?_ (mul_nonneg (pow_nonneg ha.le i) (pow_nonneg ha.le j))
    linarith only [hp₂, mul_nonneg (by linarith : 0 ≤ 7*p-15) (sub_nonneg.mpr hu₁)]
  have hC : 0 ≤ (3-p)*(1-u)/24*((1-al^i)*(1-al^j)) := by
    exact mul_nonneg
      (div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hu₂)) (by norm_num))
      (mul_nonneg (hpow i) (hpow j))
  have diff : target (i+j+1) (g+h) - oddT i j u (-2*(yy g+yy h)) =
      ((3-p)/48 - p*u/60 + d*(k i*k j)) +
      ((3-p)/48 + (7*p-15)/120*u)*(al^i*al^j) +
      (3-p)*(1-u)/24*((1-al^i)*(1-al^j)) := by
    unfold target oddT d k u
    simp only [Nat.add_sub_cancel, pow_add]
    generalize al^i = x
    generalize al^j = y
    ring_nf
    simp only [hp]
    ring
  apply sub_pos.mp
  rw [diff]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hA hB) hC
end OrderA
