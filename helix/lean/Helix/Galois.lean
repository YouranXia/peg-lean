import Helix.Fourier
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open Finset
open scoped IntermediateField
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]

/-- The generator of the standard character has exact order p. -/
theorem std_primitive (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p)) p := by
  rw [IsPrimitiveRoot.iff_def]
  constructor
  · simp [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, AddChar.map_zero_eq_one]
  · intro n hn
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
      ← (ZMod.stdAddChar (N := p)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff] at hn
    exact (ZMod.natCast_eq_zero_iff n p).mp hn

/-- Extend a subfield automorphism by fixing a transcendence basis. -/
private theorem extend_aut (K : IntermediateField ℚ ℂ) (e : K ≃ₐ[ℚ] K) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ z : K, σ (z : ℂ) = (e z : ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let a := hs.1.aevalEquiv
  let b := a.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv s e.toRingEquiv).trans
    a.toRingEquiv)
  let σ := IsAlgClosure.equivOfEquiv ℂ ℂ b
  refine ⟨{ σ with commutes' := fun q ↦ by simp }, fun z ↦ ?_⟩
  have hb : b (algebraMap K _ z) = algebraMap K _ (e z) := by
    change a (MvPolynomial.mapEquiv s e.toRingEquiv (a.symm (algebraMap K _ z))) = _
    rw [a.symm.commutes]
    change a (MvPolynomial.mapEquiv s e.toRingEquiv (MvPolynomial.C z)) = _
    simp
    exact a.commutes (e z)
  have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ b (algebraMap K _ z)
  rw [hb] at h
  exact h

/-- A Galois automorphism realizing simultaneous frequency multiplication. -/
theorem galois_W (t : ZMod p) (ht : t ≠ 0) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ (S : Finset (ZMod p)) (k : ZMod p), σ (W S k) = W S (k*t) := by
  let ζ := ZMod.stdAddChar (1 : ZMod p)
  let K := ℚ⟮ζ⟯
  have hz := std_primitive p
  haveI : IsCyclotomicExtension {p} ℚ K := by
    change IsCyclotomicExtension {p} ℚ (ℚ⟮ζ⟯).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      ((hz.isIntegral (NeZero.pos p)).tower_top (A := ℚ)).isAlgebraic]
    exact hz.adjoin_isCyclotomicExtension ℚ
  let u : K := ⟨ζ, IntermediateField.mem_adjoin_simple_self _ _⟩
  have hu : IsPrimitiveRoot u p :=
    IsPrimitiveRoot.of_map_of_injective (f := K.val) hz K.val.injective
  have hv := hu.pow_of_coprime t.val (ZMod.val_coe_unit_coprime (Units.mk0 t ht))
  have hi := Polynomial.cyclotomic.irreducible_rat (NeZero.pos p)
  have he : minpoly ℚ (hu.powerBasis ℚ).gen = minpoly ℚ (hv.powerBasis ℚ).gen := by
    rw [IsPrimitiveRoot.powerBasis_gen, IsPrimitiveRoot.powerBasis_gen,
      ← hu.minpoly_eq_cyclotomic_of_irreducible hi, ← hv.minpoly_eq_cyclotomic_of_irreducible hi]
  obtain ⟨σ, hσ⟩ := extend_aut K ((hu.powerBasis ℚ).equivOfMinpoly (hv.powerBasis ℚ) he)
  have hζ : σ ζ = ζ ^ t.val := by
    have h := hσ (hu.powerBasis ℚ).gen
    rw [PowerBasis.equivOfMinpoly_gen, IsPrimitiveRoot.powerBasis_gen,
      IsPrimitiveRoot.powerBasis_gen] at h
    exact h.trans (map_pow K.val u t.val)
  refine ⟨σ, fun S k ↦ ?_⟩
  rw [W, W, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have eq (x : ZMod p) : ZMod.stdAddChar x = ζ ^ x.val := by
    simp [ζ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  rw [eq (k*j), map_pow, hζ]
  simp only [ζ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one]
  congr 1
  ring

/-- Transfer the multiplicative identity to every nonzero frequency. -/
theorem star_transfer (a b c : Finset (ZMod p)) (r s t : ZMod p) (ht : t ≠ 0)
    (he : W a 1 * W a r = W b s * W c 1) :
    W a t * W a (r*t) = W b (s*t) * W c t := by
  obtain ⟨σ, hσ⟩ := galois_W t ht
  simpa only [map_mul, hσ, one_mul] using congrArg σ he

/-- A torsion quotient of character sums in the p-th cyclotomic field has order dividing 2p. -/
private theorem ratio_order (ho : Odd p) (S B : Finset (ZMod p))
    (ht : ∃ n : ℕ, 0 < n ∧ (W S 1 / W B 1) ^ n = 1) :
    ((W S 1 / W B 1) ^ p) ^ 2 = 1 := by
  let ζ := ZMod.stdAddChar (1 : ZMod p)
  let K := ℚ⟮ζ⟯
  have hz : IsPrimitiveRoot ζ p := std_primitive p
  haveI : IsCyclotomicExtension {p} ℚ K := by
    change IsCyclotomicExtension {p} ℚ (ℚ⟮ζ⟯).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      ((hz.isIntegral (NeZero.pos p)).tower_top (A := ℚ)).isAlgebraic]
    exact hz.adjoin_isCyclotomicExtension ℚ
  haveI := IsCyclotomicExtension.numberField {p} ℚ K
  have hmem (A : Finset (ZMod p)) : W A 1 ∈ K := by
    refine K.sum_mem fun j _ ↦ ?_
    have e : ZMod.stdAddChar (1*j) = ζ ^ j.val := by
      simp [ζ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    rw [e]
    exact pow_mem (show ζ ∈ K from IntermediateField.mem_adjoin_simple_self _ _) j.val
  let z : K := ⟨W S 1 / W B 1, K.div_mem (hmem S) (hmem B)⟩
  haveI : NeZero (orderOf z) := by
    obtain ⟨n, hn, he⟩ := ht
    refine ⟨(orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩)).ne'⟩
    apply K.val.injective
    rw [map_pow, map_one]
    exact he
  have hd := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot (IsPrimitiveRoot.orderOf z)
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := p), if_neg (Nat.not_even_iff_odd.mpr ho),
    mul_comm, orderOf_dvd_iff_pow_eq_one, pow_mul] at hd
  have h := congrArg K.val hd
  rw [map_pow, map_pow, map_one] at h
  exact h

/-- Equal sizes rule out the negative sign, leaving a translation of the indicator. -/
theorem torsion_translate (hp7 : 7 ≤ p) (S B : Finset (ZMod p)) (hc : S.card = B.card)
    (hs : S.card ≠ 0) (hB : B.card < p) (hb : W B 1 ≠ 0)
    (ht : ∃ n : ℕ, 0 < n ∧ (W S 1 / W B 1) ^ n = 1) :
    ∃ d : ZMod p, S = B.image (fun j ↦ d + j) := by
  have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  let z := W S 1 / W B 1
  let D (d : ZMod p) := B.image (fun j ↦ d + j)
  have hw (d : ZMod p) : W (D d) 1 = ZMod.stdAddChar d * W B 1 := by
    unfold W D
    rw [sum_image (fun _ _ _ _ h ↦ add_left_cancel h), mul_sum]
    simp only [one_mul, AddChar.map_add_eq_mul]
  have hz : ∃ d : ZMod p, W S 1 = W (D d) 1 ∨ W S 1 = -W (D d) 1 := by
    have aux (x : ℂ) (hx : x ^ p = 1) : ∃ d : ZMod p, x = ZMod.stdAddChar d := by
      obtain ⟨i, _, hi⟩ := (std_primitive p).eq_pow_of_pow_eq_one hx
      refine ⟨i, ?_⟩
      rw [← hi, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
    rcases sq_eq_one_iff.mp (ratio_order ho S B ht) with h | h
    · obtain ⟨d, hd⟩ := aux z h
      exact ⟨d, Or.inl ((div_eq_iff hb).mp hd |>.trans (hw d).symm)⟩
    · obtain ⟨d, hd⟩ := aux (-z) (by rw [ho.neg_pow, show z ^ p = -1 from h, neg_neg])
      refine ⟨d, Or.inr ?_⟩
      rw [hw, ← neg_mul]
      exact (div_eq_iff hb).mp (neg_eq_iff_eq_neg.mp hd)
  obtain ⟨d, hd⟩ := hz
  have hcard : (D d).card = B.card := card_image_of_injective _ (add_right_injective d)
  rcases hd with hd | hd
  · have hW (k : ZMod p) : W S k = W (D d) k := by
      by_cases hk : k = 0
      · rw [hk, W_zero, W_zero, hc, hcard]
      obtain ⟨σ, hσ⟩ := galois_W k hk
      simpa only [hσ, one_mul] using congrArg σ hd
    refine ⟨d, ?_⟩
    change S = D d
    ext j
    have h := inversion S j
    simp_rw [hW, inversion] at h
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    by_cases h1 : j ∈ S <;> by_cases h2 : j ∈ D d <;>
      simp [h1, h2, hp, Ne.symm hp] at h ⊢
  · have hW (k : ZMod p) (hk : k ≠ 0) : W S k = -W (D d) k := by
      obtain ⟨σ, hσ⟩ := galois_W k hk
      simpa only [map_neg, hσ, one_mul] using congrArg σ hd
    obtain ⟨j, hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hs)
    have he : (p : ℂ) + (if j ∈ D d then (p : ℂ) else 0) = B.card + (B.card : ℂ) := by
      have hv := inversion S j
      rw [if_pos hj] at hv
      rw [← inversion (D d) j, ← hv, ← sum_add_distrib, sum_eq_single (0 : ZMod p)]
      · simp [W_zero, hc, hcard, AddChar.map_zero_eq_one]
      · intro k _ hk
        simp [hW k hk]
      · simp
    obtain ⟨m, hm⟩ := ho
    split_ifs at he
    · have hh : p + p = B.card + B.card := by exact_mod_cast he
      omega
    · rw [add_zero] at he
      have hh : p = B.card + B.card := by exact_mod_cast he
      omega

end Helix
