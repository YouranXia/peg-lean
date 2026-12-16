import Model

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

private lemma shrink {f : ℝ → ℝ} {a b u v : ℝ} (hf : Continuous f)
    (hu : u ≤ a) (hab : a ≤ b) (hv : b ≤ v)
    (h : ∀ x ∈ Icc u v, 0 ≤ f x) :
    (∫ x in a..b, f x) ≤ ∫ x in u..v, f x := by
  apply intervalIntegral.integral_mono_interval hu hab hv _ (hf.intervalIntegrable _ _)
  exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx => h x ⟨hx.1.le,hx.2⟩

private lemma lin_step (n : ℕ) (x t : ℝ) :
    (∫ y in x-1..x+1, (2:ℝ)^n*(n+(y-t)^2) + (1-(y-x)^2)*2^n) =
    (2:ℝ)^(n+1)*((n:ℝ)+1+(x-t)^2) := by
  calc
    _ = ∫ y in x-1..x+1, (2:ℝ)^n*(2*x-2*t)*y + 2^n*(n+t^2+1-x^2) := by
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add
        (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_id,
        intervalIntegral.integral_const, smul_eq_mul]
      ring

/-- If x is at least n from either plate, no step of the n-step path is removed. -/
lemma interior (n : ℕ) {d x : ℝ} (t : ℝ)
    (hx : (n:ℝ) ≤ x) (hdx : x ≤ d-n) :
    mass n d x = (2:ℝ)^n ∧ score n d x t = (2:ℝ)^n*(n+(x-t)^2) := by
  induction n generalizing x with
  | zero => simp [mass, score]
  | succ n ih =>
    push_cast at hx hdx
    have ha : lo x = x-1 := max_eq_right (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have hb : hi d x = x+1 := min_eq_right (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have hw : x-1 ≤ x+1 := by linarith
    rw [mass, score, ha, hb, Nat.cast_succ]
    constructor
    · calc
        _ = ∫ _ in x-1..x+1, (2:ℝ)^n := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hw]
          intro y hy
          exact (ih (x := y) (by linarith [hy.1]) (by linarith [hy.2])).1
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    · apply Eq.trans _ (lin_step n x t)
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hw]
      intro y hy
      obtain ⟨hm,hs⟩ := ih (x := y) (by linarith [hy.1]) (by linarith [hy.2])
      dsimp only
      rw [hm,hs]

private lemma step_nonneg {x y : ℝ} (hy : y ∈ Icc (x-1) (x+1)) :
    0 ≤ 1-(y-x)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)]

lemma path_bounds (n : ℕ) {d x : ℝ} (t : ℝ) (hd : 0 < d) (hx : x ∈ Icc 0 d) :
    mass n d x ≤ (2:ℝ)^n ∧
    0 ≤ score n d x t ∧ score n d x t ≤ (2:ℝ)^n*(n+(x-t)^2) := by
  induction n generalizing x with
  | zero => simp [score,mass,sq_nonneg]
  | succ n ih =>
    obtain ⟨hw,ha,hb⟩ := valid hd hx
    have hlo : x-1 ≤ lo x := le_max_right _ _
    have hhi : hi d x ≤ x+1 := min_le_right _ _
    have hy' : ∀ y ∈ Icc (lo x) (hi d x), y ∈ Icc 0 d :=
      fun _ hy => ⟨ha.trans hy.1, hy.2.trans hb⟩
    have hz : ∀ y ∈ Icc (lo x) (hi d x), 0 ≤ 1-(y-x)^2 :=
      fun _ hy => step_nonneg ⟨hlo.trans hy.1, hy.2.trans hhi⟩
    have hs : Continuous (fun y => score n d y t) :=
      (score_cont n).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    have hf : Continuous (fun y => score n d y t + (1-(y-x)^2)*mass n d y) :=
      hs.add ((show Continuous (fun y : ℝ => 1-(y-x)^2) by fun_prop).mul (mass_c n d))
    have hg : Continuous (fun y : ℝ => (2:ℝ)^n*(n+(y-t)^2)+(1-(y-x)^2)*2^n) := by fun_prop
    rw [mass,score,Nat.cast_succ]
    refine ⟨?_, ?_, ?_⟩
    · calc
        _ ≤ ∫ _ in lo x..hi d x, (2:ℝ)^n :=
          intervalIntegral.integral_mono_on hw.le ((mass_c n d).intervalIntegrable _ _)
            intervalIntegrable_const (fun y hy => (ih (hy' y hy)).1)
        _ ≤ _ := by
          rw [intervalIntegral.integral_const, smul_eq_mul, pow_succ, mul_comm ((2:ℝ)^n)]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · apply intervalIntegral.integral_nonneg hw.le
      intro y hy
      exact add_nonneg (ih (hy' y hy)).2.1 (mul_nonneg (hz y hy) (mass_pos n hd (hy' y hy)).le)
    · apply le_trans _ (lin_step n x t).le
      apply le_trans _ (shrink hg hlo hw.le hhi (by
        intro y hy
        exact add_nonneg (by positivity) (mul_nonneg (step_nonneg hy) (by positivity))))
      apply intervalIntegral.integral_mono_on hw.le (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
      intro y hy
      obtain ⟨hm,_,hs'⟩ := ih (hy' y hy)
      exact add_le_add hs' (mul_le_mul_of_nonneg_left hm (hz y hy))

lemma bulk_integral {f : ℝ → ℝ} {d t u : ℝ} (hf : Continuous f) (ht : 0 ≤ t)
    (hd : 2*t ≤ d) (hb : ∀ x ∈ Icc 0 d, 0 ≤ f x ∧ f x ≤ u)
    (he : ∀ x ∈ Icc t (d-t), f x = u) :
    (d-2*t)*u ≤ (∫ x in (0:ℝ)..d, f x) ∧ (∫ x in (0:ℝ)..d, f x) ≤ d*u := by
  have hd' : 0 ≤ d := by linarith
  have hw : t ≤ d-t := by linarith
  constructor
  · apply le_trans _ (shrink hf ht hw (by linarith) (fun x hx => (hb x hx).1))
    have hh : (∫ x in t..d-t, f x) = ∫ _ in t..d-t, u := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hw]
      exact he
    rw [hh, intervalIntegral.integral_const, smul_eq_mul]
    exact le_of_eq (by ring)
  · calc
      _ ≤ ∫ _ in (0:ℝ)..d, u := intervalIntegral.integral_mono_on hd'
        (hf.intervalIntegrable _ _) intervalIntegrable_const (fun x hx => (hb x hx).2)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- A two-sided tail bound, also proving the correct free-space limit for fixed n. -/
theorem wide (n : ℕ) {d : ℝ} (hd : 0 < d) (hwide : 4*(n:ℝ) ≤ d) :
    |objective n d - n| ≤ 4*(n:ℝ)^2/d := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hw : 2*(n:ℝ) ≤ d := by linarith
  have hmass : (d-2*n)*2^n ≤ denom n d ∧ denom n d ≤ d*2^n :=
    bulk_integral (mass_c n d) hn hw
      (fun _ hx => ⟨(mass_pos n hd hx).le,(path_bounds n 0 hd hx).1⟩)
      (fun _ hx => (interior n 0 hx.1 hx.2).1)
  have hscore : (d-2*n)*(2^n*n) ≤ numer n d ∧ numer n d ≤ d*(2^n*n) := by
    apply bulk_integral (score_c n d) hn hw
    · intro x hx
      simpa using (path_bounds n x hd hx).2
    · intro x hx
      simpa using (interior n x hx.1 hx.2).2
  have ha := mul_le_mul_of_nonneg_left hmass.2 hn
  have hb := mul_le_mul_of_nonneg_left hmass.1 hn
  have he : |numer n d - n*denom n d| ≤ 2*(n:ℝ)^2*2^n := by
    rw [abs_le]
    constructor <;> linarith [hscore.1,hscore.2]
  have hden := denom_pos n hd
  rw [objective, div_sub' hden.ne', mul_comm (denom n d) (n:ℝ), abs_div, abs_of_pos hden]
  apply (div_le_div_of_nonneg_right he hden.le).trans
  rw [div_le_div_iff₀ hden hd]
  have hl : d*2^n ≤ 2*denom n d := by
    linarith [hmass.1, mul_le_mul_of_nonneg_right hwide (show 0 ≤ (2:ℝ)^n by positivity)]
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (n:ℝ))]

def minimizers (n : ℕ) := {d : ℝ | 0 < d ∧ ∀ x : ℝ, 0 < x → objective n d ≤ objective n x}

def cap (n : ℕ) := 48*(n:ℝ)^2

lemma outside (n : ℕ) (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d)
    (hout : d ∉ Icc 1 (cap n)) : objective n 1 < objective n d := by
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  cases n with
  | zero => omega
  | succ k =>
    rw [objective_narrow k zero_lt_one le_rfl]
    push_cast at h2
    rcases lt_or_ge d 1 with h|h
    · rw [objective_narrow k hd h.le]
      have hsq : d^2 < 1 := by nlinarith
      nlinarith [mul_pos (show 0 < (k:ℝ) by linarith) (sub_pos.mpr hsq)]
    · have hcap : 48*((k.succ:ℕ):ℝ)^2 < d :=
        lt_of_not_ge fun hl => hout ⟨h,hl⟩
      have hn' : (2:ℝ) ≤ (k.succ:ℕ) := by exact_mod_cast hn
      have hwide : 4*((k.succ:ℕ):ℝ) ≤ d := by nlinarith
      have hlow := (abs_le.mp (wide k.succ hd hwide)).1
      have hr : 4*((k.succ:ℕ):ℝ)^2/d < 1/12 := by rw [div_lt_iff₀ hd]; linarith
      push_cast at hlow hr
      linarith

/-- Existence and compactness, without any spectral or asymptotic assumptions. -/
theorem attained (n : ℕ) (hn : 2 ≤ n) :
    (minimizers n).Nonempty ∧ IsCompact (minimizers n) := by
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hc : 1 ≤ cap n := by unfold cap; nlinarith
  have h1 : (1:ℝ) ∈ Icc 1 (cap n) := left_mem_Icc.mpr hc
  have hs : Icc 1 (cap n) ⊆ Ioi (0:ℝ) :=
    fun _ hx => lt_of_lt_of_le zero_lt_one hx.1
  obtain ⟨a,ha,hma⟩ := isCompact_Icc.exists_isMinOn ⟨1,h1⟩ ((objective_cont n).mono hs)
  have hglob : ∀ d : ℝ, 0 < d → objective n a ≤ objective n d := by
    intro d hd
    by_cases h : d ∈ Icc 1 (cap n)
    · exact isMinOn_iff.mp hma d h
    · exact (isMinOn_iff.mp hma 1 h1).trans (outside n hn hd h).le
  refine ⟨⟨a,hs ha,hglob⟩,?_⟩
  let g := fun d : ℝ => objective n (max 1 d)
  have hg : Continuous g := (objective_cont n).comp_continuous
    (continuous_const.max continuous_id) (fun x => show (0:ℝ) < max 1 x from lt_of_lt_of_le zero_lt_one (le_max_left 1 x))
  have eq : minimizers n = Icc 1 (cap n) ∩ {d | g d = objective n a} := by
    ext d
    constructor
    · rintro ⟨hd,hm⟩
      have hi : d ∈ Icc 1 (cap n) := by
        by_contra hout
        exact (outside n hn hd hout).not_ge (hm 1 zero_lt_one)
      refine ⟨hi, ?_⟩
      change objective n (max 1 d) = objective n a
      rw [max_eq_right hi.1]
      exact le_antisymm (hm _ (hs ha)) (hglob d hd)
    · rintro ⟨hi,he⟩
      change objective n (max 1 d) = objective n a at he
      rw [max_eq_right hi.1] at he
      refine ⟨hs hi,?_⟩
      rw [he]
      exact hglob
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_eq hg continuous_const)

#print axioms wide
#print axioms attained
end
end Slit
