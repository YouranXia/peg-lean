import OrderA.Stretch
import OrderA.EdgesMore
import OrderA.Words
namespace OrderA
noncomputable section
open Letter Kind

@[simp] theorem count_core (x : Block) : x.core.count b = 0 := by
  rcases x with ⟨k,n,g⟩
  cases k <;> simp [Block.core]
@[simp] theorem count_gap (x : Block) : x.word.count b = x.g := by
  simp [Block.word]

def zeroFee : Kind → ℝ
  | ea => 0.847
  | ec => 0.869
  | oa => 0.903
  | oc => 0.878

def fee (x : Block) : ℝ :=
  if x.g = 0 then zeroFee x.k else if x.g = 1 then 0.9524 else 0.9435

theorem fee0 (x : Block) : 0 ≤ fee x := by
  unfold fee
  split
  · cases x.k <;> norm_num [zeroFee]
  · split <;> norm_num
theorem fee_le (x : Block) : fee x ≤ 0.9524 := by
  unfold fee
  split
  · cases x.k <;> norm_num [zeroFee]
  · split <;> norm_num
theorem fee_zero (x : Block) (hx : x.g = 0) : fee x ≤ 0.903 := by
  rw [fee, if_pos hx]
  cases x.k <;> norm_num [zeroFee]

theorem cap_zeroFee (x : Block) : Cap x.first x.last x.core (zeroFee x.k) := by
  rcases x with ⟨k,n,g⟩
  cases k
  · simp only [Block.first,Block.last,Block.core,zeroFee,ac_end]
    exact (cap_ac n).pre edge_acc
  · simp only [Block.first,Block.last,Block.core,zeroFee,ca_end]
    exact (cap_ca n).pre edge_caa
  · exact (cap_ac n).pre edge_aa
  · exact (cap_ca n).pre edge_cc

theorem cap_payment (x y : Block) (link : Link x y) : Cap x.first y.first x.word (fee x) := by
  unfold Block.word fee
  split
  next h =>
    rw [h,run_zero,List.append_nil, ← link h]
    exact cap_zeroFee x
  next h =>
    obtain ⟨w,hw,hcap⟩ := core_end x
    rw [hw,List.append_assoc]
    apply hcap.pre
    split
    next hh =>
      rw [hh]
      exact ((to_b _ (last_ne x)).trans (from_b _ (start_ne y))).weaken
        (by norm_num) (by norm_num)
    next hh =>
      obtain ⟨n, hn⟩ : ∃ n, x.g = n+2 := ⟨x.g-2, by omega⟩
      have H : Cap x.last b [x.last,b] 0.9667 := by
        have hx := last_ne x
        cases hl : x.last
        · exact edge_abb
        · exact (hx hl).elim
        · exact edge_cbb
      rw [hn, show run (n+2) = [b] ++ (run n ++ [b]) by
        rw [show n+2=1+(n+1) by omega, run_add,run_add n 1]; rfl]
      simpa only [List.append_assoc] using
        ((H.post (cap_run n)).trans (from_b _ (start_ne y))).weaken
          (by norm_num) (show (0.9667:ℝ)*0.9759 ≤ 0.9435 by norm_num)

theorem cap_rate (x y : Block) (xs : List Block) (hc : ChainTo y x xs)
    (d u : ℝ) (hu : 1 ≤ u) (hd : 0.903 ≤ d) (hdu : 0.9524 ≤ d*u) :
    Cap x.first y.first (flat (x::xs)) (d^(xs.length+1)*u^((flat (x::xs)).count b)) := by
  have single (i j : Block) (hl : Link i j) :
      Cap i.first j.first i.word (d*u^i.g) := by
    apply (cap_payment i j hl).weaken (fee0 _)
    by_cases h : i.g = 0
    · simpa only [h,pow_zero,mul_one] using (fee_zero i h).trans hd
    refine (fee_le _).trans (hdu.trans (mul_le_mul_of_nonneg_left ?_ (by linarith)))
    simpa only [pow_one] using pow_le_pow_right₀ hu (show 1 ≤ i.g by omega)
  induction xs generalizing x with
  | nil =>
    simpa [flat] using single x y hc
  | cons z zs ih =>
    rw [ChainTo] at hc
    have H := (single x z hc.1).trans (ih z hc.2)
    rw [show flat (x::z::zs) = x.word ++ flat (z::zs) by rfl,
      List.count_append,count_gap,List.length_cons,pow_add u,pow_succ d (zs.length+1)]
    convert H using 1
    ring
end
end OrderA
