import OrderA.TraceA
import OrderA.Optimize
import OrderA.Words
namespace OrderA
open Letter Kind

/-- Two linked blocks attain the bound only in the runner-up bracelet. -/
theorem two_blocks (x y : Block) (r s : ℕ) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hw : Counts r s (flat [x,y])) (hxy : Link x y) (hyx : Link y x) :
    Z (flat [x,y]) ≤ scale r s * target r s ∧
    (scale r s * target r s ≤ Z (flat [x,y]) → Brace (flat [x,y]) (nextW r s)) := by
  let Good (w : Word) := Z w ≤ scale r s * target r s ∧
    (scale r s * target r s ≤ Z w → Brace w (nextW r s))
  have swap {u v : Word} (hv : Good (v ++ u)) : Good (u ++ v) := by
    have e : List.IsRotated (u ++ v) (v ++ u) := List.isRotated_append
    exact ⟨(rot_Z e).le.trans hv.1, fun h ↦ rot_brace e (hv.2 (h.trans (rot_Z e).le))⟩
  have strict {w : Word} (hlt : Z w < scale r s * target r s) : Good w :=
    ⟨hlt.le, fun h ↦ (hlt.not_ge h).elim⟩
  have same (i j g h : ℕ) (hg : g ≠ 0) (hh : h ≠ 0)
      (er : i + 1 + (j + 1) = r) (es : g + h = s) :
      scale (i+1+(j+1)) (g+h) * evenT (i+1) (j+1) (uu (g+h)) (-20*(yy g+yy h)) <
        scale r s * target r s := by
    have hz : -20*(yy g+yy h) < 25 + 16*uu (g+h) := by
      rw [← yy_mul]
      have ha := yy_pos_rng g hg
      have hb := yy_pos_rng h hh
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    have opt := even_opt (i+1) (j+1) (g+h) (by omega) (by omega) (by omega) _ hz.le
    rw [← er, ← es]
    exact mul_lt_mul_of_pos_left (lt_of_not_ge fun e ↦ hz.ne (opt.2 e).1) (scale_pos _ _)
  have opposite (i j g h : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
      (er : i+j = r) (es : g+h = s) :
      Good ((ac i ++ run g) ++ (ca j ++ run h)) := by
    have hs' : 1 ≤ g+h := by omega
    have hb : 0 < 25 - 16*yy h := by linarith [(yy_rng h).2]
    have hz : 25*yy g + 16*yy h ≤ 25 + 16*uu (g+h) := by
      rw [← yy_mul]
      linarith [mul_nonneg (sub_nonneg.mpr (yy_rng g).2) hb.le]
    have opt := even_opt i j (g+h) hi hj hs' _ hz
    unfold Good
    rw [← er, ← es, ← List.append_assoc, Z_opposite]
    refine ⟨mul_le_mul_of_nonneg_left opt.1 (scale_pos _ _).le, fun e ↦ ?_⟩
    obtain ⟨heq, hend⟩ := opt.2 (le_of_mul_le_mul_left e (scale_pos _ _))
    rw [← yy_mul] at heq
    have hy : yy g = 1 := by
      by_contra hn
      have ha := sub_pos.mpr (lt_of_le_of_ne (yy_rng g).2 hn)
      linarith [mul_pos ha hb]
    have hg : g = 1 := by
      cases g with
      | zero => rw [yy_zero] at hy; norm_num at hy
      | succ m =>
        cases m with
        | zero => rfl
        | succ n => rw [yy_succ, yy_succ] at hy; linarith [(yy_rng n).2]
    subst g
    simpa only [Nat.add_sub_cancel_left] using next_shape i j (1+h) hend hs'
  have odd (i j g h : ℕ) (hg : 1 ≤ g) (hh : 1 ≤ h)
      (er : i+j = r-1) (es : g+h = s) :
      Good ((ac i ++ [a] ++ run g) ++ (ca j ++ [c] ++ run h)) := by
    apply strict
    have hr' : r-1+1 = r := Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hr)
    rw [← hr', ← er, ← es, ← List.append_assoc, ← List.append_assoc, Z_odd]
    exact mul_lt_mul_of_pos_left (odd_lt i j g h hg hh) (scale_pos _ _)
  simp only [flat, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hw ⊢
  change Good (x.word ++ y.word)
  obtain ⟨kx,i,g⟩ := x
  obtain ⟨ky,j,h⟩ := y
  cases kx <;> cases ky <;>
    simp [Counts, Block.word, Block.core, Link, Block.last, Block.first] at hw hxy hyx <;>
    try omega
  · apply strict
    change Z ((ac (i+1) ++ run g) ++ (ac (j+1) ++ run h)) < _
    rw [← List.append_assoc, Z_same_a]
    exact same i j g h hxy hyx (by omega) (by omega)
  · exact opposite (i+1) (j+1) g h (by omega) (by omega) (by omega) (by omega)
  · exact swap (opposite (j+1) (i+1) h g (by omega) (by omega) (by omega) (by omega))
  · apply strict
    change Z ((ca (i+1) ++ run g) ++ (ca (j+1) ++ run h)) < _
    rw [← List.append_assoc, Z_same_c]
    exact same i j g h hxy hyx (by omega) (by omega)
  · exact odd i j g h (by omega) (by omega) (by omega) (by omega)
  · exact swap (odd j i h g (by omega) (by omega) (by omega) (by omega))
end OrderA
