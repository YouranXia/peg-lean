import Existence
import Scale

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

open Filter Topology

def root4 (n : ℕ) := Real.sqrt (Real.sqrt (n:ℝ))
lemma root4_sq (n : ℕ) : (root4 n)^2 = Real.sqrt (n:ℝ) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)
lemma root4_four (n : ℕ) : (root4 n)^4 = (n:ℝ) := by
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul, root4_sq, Real.sq_sqrt (by positivity)]

lemma root4_large : Tendsto root4 atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

def excess (n : ℕ) (d : ℝ) := objective n d - 2*(n:ℝ)/3

/-- These are precisely the two uniform, large-width estimates (4) and (3).
They are hypotheses, not declarations of new axioms. -/
structure GlobalEstimates (c K : ℝ) : Prop where
  cpos : 0 < c
  Kpos : 0 < K
  lower : ∀ n : ℕ, 2 ≤ n → ∀ d : ℝ, 1 ≤ d →
    c*((n:ℝ)/d^2 + min (d^2) (n:ℝ)) - K ≤ excess n d
  expand : ∀ n : ℕ, 2 ≤ n → ∀ d : ℝ, 1 ≤ d →
    |excess n d - (A*((n:ℝ)/d^2) + B*d^2)| ≤
      K*(1 + (n:ℝ)/d^3 + d + d^2*Real.exp (-c*(n:ℝ)/d^2))

lemma toBounds {c K : ℝ} (h : GlobalEstimates c K) (n : ℕ) (hn : 2 ≤ n) :
    Bounds (excess n) (root4 n) c K := by
  refine ⟨h.cpos,h.Kpos,?_,?_,?_⟩
  · intro d hd hd1
    unfold excess
    rw [root4_four]
    cases n with
    | zero => simp at hn
    | succ m =>
      rw [objective_narrow m hd hd1, Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_left (show d^2 ≤ 1 by nlinarith) (Nat.cast_nonneg (α := ℝ) m)]
  · rw [root4_four]
    exact h.lower n hn
  · unfold profile
    rw [root4_four]
    exact h.expand n hn

def Rates : Prop :=
  ∃ P : ℝ, 0 < P ∧ ∀ᶠ n : ℕ in atTop, ∀ d ∈ minimizers n,
    |d / root4 n - κ| ≤ P / Real.sqrt (root4 n) ∧
    |objective n d - 2*(n:ℝ)/3 - 2*Real.sqrt (A*B)*Real.sqrt (n:ℝ)| ≤ P * root4 n

theorem rates_of_estimates {c K : ℝ} (h : GlobalEstimates c K) : Rates := by
  obtain ⟨R,P,hP,ho⟩ := optimize h.cpos h.Kpos
  refine ⟨P,hP,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ), root4_large.eventually (eventually_ge_atTop R)]
    with n hn hr
  intro d hd
  have ht := ho (root4 n) hr (excess n) (toBounds h n hn) d hd.1
    (fun x hx => sub_le_sub (hd.2 x hx) le_rfl)
  simpa only [excess,floorVal,root4_sq] using ht

theorem limit_of_rates (h : Rates) (d : ℕ → ℝ)
    (hd : ∀ᶠ n : ℕ in atTop, d n ∈ minimizers n) :
    Tendsto (fun n => d n / root4 n) atTop (𝓝 κ) := by
  obtain ⟨P,_,hp⟩ := h
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp root4_large)
      (a := P))
  filter_upwards [hd,hp] with n hn hpn
  rw [Real.dist_eq]
  exact (hpn (d n) hn).1

def physical (b : ℝ) (n : ℕ) (D : ℝ) := b^2 * objective n (D/b)
def optimal (b : ℝ) (n : ℕ) :=
  {D : ℝ | 0 < D ∧ ∀ X : ℝ, 0 < X → physical b n D ≤ physical b n X}

theorem change_units {b D : ℝ} (hb : 0 < b) (n : ℕ) :
    D ∈ optimal b n ↔ D/b ∈ minimizers n := by
  have hb2 : 0 < b^2 := by positivity
  constructor
  · intro h
    refine ⟨div_pos h.1 hb, fun x hx => ?_⟩
    have hw := h.2 (x*b) (mul_pos hx hb)
    unfold physical at hw
    rw [mul_div_cancel_right₀ _ hb.ne'] at hw
    exact le_of_mul_le_mul_left hw hb2
  · intro h
    exact ⟨by simpa [hb.ne'] using mul_pos h.1 hb, fun X hX =>
      mul_le_mul_of_nonneg_left (h.2 (X/b) (div_pos hX hb)) hb2.le⟩

theorem physical_attained {b : ℝ} (hb : 0 < b) (n : ℕ) (hn : 2 ≤ n) :
    (optimal b n).Nonempty ∧ IsCompact (optimal b n) := by
  have hs : optimal b n = (fun d => d*b) '' minimizers n := by
    ext D
    rw [change_units hb]
    constructor
    · exact fun h => ⟨D/b,h,div_mul_cancel₀ D hb.ne'⟩
    · rintro ⟨d,hd,rfl⟩
      simpa [hb.ne'] using hd
  rw [hs]
  obtain ⟨hne,hcmp⟩ := attained n hn
  exact ⟨hne.image _,hcmp.image (continuous_id.mul continuous_const)⟩

theorem physical_rates (h : Rates) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, 0 < b → ∀ D ∈ optimal b n,
      |D / (b*root4 n) - κ| ≤ P / Real.sqrt (root4 n) ∧
      |physical b n D - b^2*(2*(n:ℝ)/3 + 2*Real.sqrt (A*B)*Real.sqrt (n:ℝ))|
        ≤ b^2*(P * root4 n) := by
  obtain ⟨P,hP,hp⟩ := h
  refine ⟨P,hP,?_⟩
  filter_upwards [hp] with n hn
  intro b hb D hD
  obtain ⟨h₁,h₂⟩ := hn _ ((change_units hb n).mp hD)
  rw [← div_div]
  refine ⟨h₁,?_⟩
  unfold physical
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),← sub_sub]
  exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)

#print axioms physical_attained
#print axioms rates_of_estimates
#print axioms limit_of_rates
#print axioms physical_rates
end
end Slit
