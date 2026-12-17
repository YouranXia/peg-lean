import OrderA.Fee
namespace OrderA
open Letter Kind
def spin : Kind → ℤ
  | ea | ec => 0
  | oa => 1
  | oc => -1

def Balanced (x y z : Block) : Prop := spin x.k + spin y.k + spin z.k = 0

theorem Balanced.rot {x y z : Block} (h : Balanced x y z) : Balanced y z x := by
  unfold Balanced at *
  omega

theorem imbalance (x : Block) :
    (x.word.count a : ℤ) - x.word.count c = spin x.k := by
  rcases x with ⟨k,n,g⟩
  cases k <;> simp [Block.word,Block.core,spin]

theorem balanced_of_counts (x y z : Block) (r s : ℕ)
    (hw : Counts r s (flat [x,y,z])) : Balanced x y z := by
  unfold Balanced
  rw [← imbalance,← imbalance,← imbalance]
  simp only [Counts,flat,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append] at hw
  omega

def Under (w : Word) (d : ℝ) : Prop :=
  ∃ (v : Word) (i : Letter) (t : ℝ), List.IsRotated w v ∧ 0 ≤ t ∧ t < d ∧ Cap i i v t

theorem Under.rot {w v : Word} {d : ℝ} (hr : List.IsRotated w v) (h : Under v d) :
    Under w d := by
  obtain ⟨z,i,t,hz,ht,he,hc⟩ := h
  exact ⟨z,i,t,hr.trans hz,ht,he,hc⟩

theorem rot3 (x y z : Block) : List.IsRotated (flat [x,y,z]) (flat [y,z,x]) := by
  simpa [flat,List.append_assoc] using List.isRotated_append (l := x.word) (l' := y.word ++ z.word)

theorem under_self {w : Word} {i : Letter} {t d : ℝ} (h : Cap i i w t) (ht : 0 ≤ t)
    (he : t < d) : Under w d :=
  ⟨w,i,t,List.IsRotated.refl _,ht,he,h⟩
end OrderA
