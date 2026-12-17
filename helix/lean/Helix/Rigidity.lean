import Helix.Orbit
import Helix.Torsion
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Helix
variable {p : ℕ} [Fact p.Prime]

def mirror (B : Finset (ZMod p)) : Finset (ZMod p) := B.image (fun j ↦ -j)

theorem mirror_W (B : Finset (ZMod p)) (t : ZMod p) :
    W (mirror B) t = W B (-t) := by
  unfold W mirror
  rw [sum_image (fun _ _ _ _ e ↦ neg_injective e)]
  simp [neg_mul, mul_neg]

theorem flat_ne {S : Finset (ZMod p)} (hf : Flat S) {k : ZMod p} (hk : k ≠ 0) :
    W S k ≠ 0 := by
  intro hw
  have he := hf k hk
  rw [hw, norm_zero, zero_pow (by decide : 2 ≠ 0)] at he
  exact (show 0 < h p by unfold h; positivity).ne he

theorem pick_phase (hp7 : 7 ≤ p) (hp4 : p % 4 = 3) {S : Finset (ZMod p)}
    (hf : Flat S) {r : ZMod p} (hr : r ≠ 0) (ha : r-1 ≠ 0)
    (he : T S 1 r + h p / 2 = 0) :
    ∃ B : Finset (ZMod p), (B = Q p ∨ B = mirror (Q p)) ∧
      W S 1 * W S (r-1) = W S r * W B 1 := by
  let z := W S 1 * W S (r-1) / W S r
  have pos : 0 < h p := by unfold h; positivity
  have hn : ‖z‖ ^ 2 = h p := by
    unfold z
    rw [norm_div, norm_mul, div_pow, mul_pow, hf _ one_ne_zero, hf _ ha, hf _ hr,
      mul_div_cancel_right₀ _ pos.ne']
  have hz : z.re = -(1/2) := by
    have hid : z * (h p : ℂ) = W S 1 * W S (r-1) * conj (W S r) := by
      rw [← hf _ hr, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold z
      rw [← mul_assoc, div_mul_cancel₀ _ (flat_ne hf hr)]
    unfold T at he
    rw [← hid, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero] at he
    apply mul_right_cancel₀ pos.ne'
    linarith
  obtain ⟨_,hq,hre,_⟩ := paley hp7 hp4
  have hq1 := hq 1 one_ne_zero
  rw [Complex.sq_norm, Complex.normSq_apply, hz] at hn
  rw [Complex.sq_norm, Complex.normSq_apply, hre 1 one_ne_zero] at hq1
  have hi : z.im ^ 2 = (W (Q p) 1).im ^ 2 := by linarith
  have lift (B : Finset (ZMod p)) (hv : z = W B 1) :
      W S 1 * W S (r-1) = W S r * W B 1 :=
    ((div_eq_iff (flat_ne hf hr)).mp hv).trans (mul_comm _ _)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with hi | hi
  · exact ⟨Q p, Or.inl rfl, lift _ (Complex.ext (hz.trans
      (hre 1 one_ne_zero).symm) hi)⟩
  · refine ⟨mirror (Q p), Or.inr rfl, lift _ ?_⟩
    rw [mirror_W, W_neg]
    exact Complex.ext (hz.trans (hre 1 one_ne_zero).symm) hi

theorem classify (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    {S : Finset (ZMod p)} (hc : S.card = (p-1)/2) (hf : Flat S)
    (ht : ∀ k l, k ≠ 0 → l ≠ 0 → k ≠ l → 0 ≤ T S k l + h p / 2) :
    OptimalShape S := by
  obtain ⟨hq,hfQ,_,r,hr,ha⟩ := paley hp7 hp4
  have hr0 := ((mem_Q _).mp hr).1
  have ha0 := ((mem_Q _).mp ha).1
  have he := zero_edge hp7 hp4 hc hf ht hr ha0
  obtain ⟨B,hB,hprod⟩ := pick_phase hp7 hp4 hf hr0 ha0 he
  have hcB : B.card = (p-1)/2 := by
    rcases hB with rfl | rfl
    · exact hq
    · rw [mirror, card_image_of_injective _ neg_injective, hq]
  have hb (t : ZMod p) (ht0 : t ≠ 0) : W B t ≠ 0 := by
    rcases hB with rfl | rfl
    · exact flat_ne hfQ ht0
    · rw [mirror_W]
      exact flat_ne hfQ (neg_ne_zero.mpr ht0)
  have scale (a : ZMod p) (ha' : a ∈ Q p) (t : ZMod p) : W B (a*t) = W B t := by
    rcases hB with rfl | rfl
    · exact W_scale ha' t
    · rw [mirror_W, mirror_W, ← mul_neg, W_scale ha']
  let b := fun t ↦ W S t / W B t
  have hn (t : ZMod p) (ht0 : t ≠ 0) : b t ≠ 0 :=
    div_ne_zero (flat_ne hf ht0) (hb t ht0)
  have hm (t : ZMod p) (ht0 : t ≠ 0) : b t * b ((r-1)*t) = b (r*t) := by
    unfold b
    rw [scale _ ha, scale _ hr, div_mul_div_comm, star_transfer S S B (r-1) r t ht0 hprod]
    field_simp [hb t ht0]
  have hz := torsion r hr0 ha0 (square_odd hp4 hr) b hn hm
  obtain ⟨d,hd⟩ := torsion_translate hp7 S B (hc.trans hcB.symm)
    (by omega) (by omega) (hb 1 one_ne_zero) hz
  refine ⟨d, ?_⟩
  rcases hB with rfl | rfl
  · exact Or.inl hd
  · right
    simpa only [mirror,image_image,Function.comp_def,sub_eq_add_neg] using hd

end Helix
