import Helix.Fourier
import Mathlib.Algebra.Category.Grp.Injective

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]

/-- A real solution of the additive recurrence vanishes at the identity. -/
private theorem recurrence_zero (r a : ZMod p) (hr : r ≠ 0) (ha : a ≠ 0)
    (ho : Odd (orderOf r)) (x : ZMod p → ℝ)
    (he : ∀ t, x t + x (a * t) = x (r * t)) : x 1 = 0 := by
  have hs (c : ZMod p) (hc : c ≠ 0) (f : ZMod p → ℝ) :
      ∑ t, f (c * t) = ∑ t, f t :=
    Equiv.sum_comp (Equiv.mulLeft₀ c hc) f
  have hpoint (t : ZMod p) :
      (x (r * (r * t)) - x (r * t) + x t) ^ 2 =
      x (r * (r * t)) ^ 2 - x (r * t) ^ 2 - x (a * (r * t)) ^ 2 +
        x t ^ 2 - x (a * t) ^ 2 + x (a * (a * t)) ^ 2 := by
    rw [← he (r * t), mul_left_comm a r t, ← he (a * t), ← he t]
    ring
  have hz : ∑ t, (x (r * (r * t)) - x (r * t) + x t) ^ 2 = 0 := by
    simp only [hpoint, sum_add_distrib, sum_sub_distrib]
    rw [hs r hr (fun t ↦ x (r * t) ^ 2), hs r hr (fun t ↦ x (a * t) ^ 2),
      hs a ha (fun t ↦ x (a * t) ^ 2), hs r hr (fun t ↦ x t ^ 2),
      hs a ha (fun t ↦ x t ^ 2)]
    ring
  have hrec (t : ZMod p) : x (r * (r * t)) - x (r * t) + x t = 0 := by
    exact sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hz t (mem_univ t))
  have hneg (t : ZMod p) : x (r ^ 3 * t) = -x t := by
    rw [pow_succ, pow_two, mul_assoc, mul_assoc]
    linarith only [hrec (r * t), hrec t]
  have hiter (n : ℕ) : x ((r ^ 3) ^ n * 1) = (-1) ^ n * x 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, hneg, ih, pow_succ']
      ring
  have hi := hiter (orderOf r)
  rw [← pow_mul, Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow, one_mul,
    ho.neg_one_pow] at hi
  linarith

/-- The multiplicative recurrence forces the value at the identity to be a root of unity. -/
theorem torsion (r : ZMod p) (hr : r ≠ 0) (ha : r-1 ≠ 0)
    (ho : Odd (orderOf r))
    (b : ZMod p → ℂ) (hne : ∀ t, t ≠ 0 → b t ≠ 0)
    (heq : ∀ t, t ≠ 0 → b t * b ((r-1)*t) = b (r*t)) :
    ∃ n : ℕ, 0 < n ∧ b 1 ^ n = 1 := by
  let u : ZMod p → ℂˣ := fun t ↦ if ht : t = 0 then 1 else Units.mk0 (b t) (hne t ht)
  have hv (t : ZMod p) (ht : t ≠ 0) : (u t : ℂ) = b t := by simp [u, ht]
  have hu (t : ZMod p) : u t * u ((r - 1) * t) = u (r * t) := by
    by_cases ht : t = 0
    · simp [ht, u]
    apply Units.ext
    rw [Units.val_mul, hv _ ht, hv _ (mul_ne_zero ha ht), hv _ (mul_ne_zero hr ht)]
    exact heq t ht
  rw [← isOfFinOrder_iff_pow_eq_one, ← hv 1 one_ne_zero, Units.isOfFinOrder_val]
  by_contra hn
  let e := zmultiplesHom (Additive ℂˣ) (Additive.ofMul (u 1))
  have hei : Function.Injective e := by
    intro i j hij
    exact (injective_zpow_iff_not_isOfFinOrder.mpr hn) hij
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    e hei (Int.castAddHom ℝ)
  let x : ZMod p → ℝ := fun t ↦ f (Additive.ofMul (u t))
  have he (t : ZMod p) : x t + x ((r - 1) * t) = x (r * t) := by
    unfold x
    rw [← map_add, ← hu t]
    rfl
  have hx : x 1 = 1 := by
    have h1 := DFunLike.congr_fun hf (1 : ℤ)
    simpa [e, x] using h1
  exact one_ne_zero (hx.symm.trans (recurrence_zero r (r - 1) hr ha ho x he))

end Helix
