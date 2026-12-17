import OrderA.Blocks
namespace OrderA
open Letter Kind

/-- Prepending the opposite letter extends the alternating core without changing its end. -/
private theorem extendCore (d : Letter) (x : Block) (hd : d ≠ b) (hne : d ≠ x.first) :
    ∃ t : Block, t.word = d :: x.word ∧ t.last = x.last ∧ t.g = x.g := by
  have swap (i : ℕ) : a :: ca i = ac i ++ [a] ∧ c :: ac i = ca i ++ [c] := by
    induction i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih =>
      rw [show ca (i+1) = c :: a :: ca i by simp [ca, List.replicate_succ],
          show ac (i+1) = a :: c :: ac i by simp [ac, List.replicate_succ]]
      simp only [List.cons_append, List.cons.injEq, true_and]
      exact ih
  obtain ⟨k, n, g⟩ := x
  cases d <;> cases k <;> simp [Block.first] at hd hne
  · refine ⟨⟨oa, n+1, g⟩, ?_, rfl, rfl⟩
    simp only [Block.word, Block.core, ← (swap (n+1)).1, List.cons_append]
  · refine ⟨⟨ea, n, g⟩, ?_, rfl, rfl⟩
    simp only [Block.word, Block.core]
    rw [show ac (n+1) = a :: c :: ac n by simp [ac, List.replicate_succ], (swap n).2]
    rfl
  · refine ⟨⟨oc, n+1, g⟩, ?_, rfl, rfl⟩
    simp only [Block.word, Block.core, ← (swap (n+1)).2, List.cons_append]
  · refine ⟨⟨ec, n, g⟩, ?_, rfl, rfl⟩
    simp only [Block.word, Block.core]
    rw [show ca (n+1) = c :: a :: ca n by simp [ca, List.replicate_succ], (swap n).1]
    rfl

/-- Split off the leading run. Any positive trailing run closes the chain to any block. -/
private theorem splitRuns (w : Word) :
    ∃ n u, w = run n ++ u ∧ (u ≠ [] → ∀ m : ℕ, ∃ x xs,
      u ++ run (m+1) = flat (x :: xs) ∧ ∀ y, ChainTo y x xs) := by
  induction w with
  | nil => exact ⟨0, [], rfl, fun h ↦ (h rfl).elim⟩
  | cons d w ih =>
    obtain ⟨n, u, rfl, hu⟩ := ih
    by_cases hd : d = b
    · subst d
      exact ⟨n+1, u, by simp [run, List.replicate_succ], hu⟩
    refine ⟨0, d :: (run n ++ u), rfl, ?_⟩
    intro _ m
    have single (i : ℕ) : ∃ t : Block, t.word = d :: run i ∧ t.last = d ∧ t.g = i := by
      cases d with
      | a => exact ⟨⟨oa, 0, i⟩, rfl, rfl, rfl⟩
      | b => exact (hd rfl).elim
      | c => exact ⟨⟨oc, 0, i⟩, rfl, rfl, rfl⟩
    by_cases he : u = []
    · subst u
      obtain ⟨t, ht, _, hg⟩ := single (n + (m+1))
      refine ⟨t, [], ?_, ?_⟩
      · simp [flat, ht, run, List.replicate_add]
      · simp [ChainTo, Link, hg]
    obtain ⟨x, xs, hx, hc⟩ := hu he m
    rw [List.cons_append, List.append_assoc, hx]
    by_cases hlink : n = 0 → d = x.first
    · obtain ⟨t, ht, hl, hg⟩ := single n
      refine ⟨t, x :: xs, ?_, fun y ↦ ⟨?_, hc y⟩⟩
      · simp [flat, ht]
      · simpa only [Link, hl, hg] using hlink
    push Not at hlink
    obtain ⟨rfl, hne⟩ := hlink
    obtain ⟨t, ht, hl, hg⟩ := extendCore d x hd hne
    refine ⟨t, xs, ?_, ?_⟩
    · simp [flat, ht, run]
    · cases xs <;> simpa only [ChainTo, Link, hl, hg] using hc

/-- Cut after a separator, parse the linear word, and move all leading separators to the end. -/
theorem decompose (r s : ℕ) (w : Word) (hr : 2 ≤ r) (hs : 1 ≤ s) (hw : Counts r s w) :
    ∃ x xs, List.IsRotated w (flat (x::xs)) ∧ ChainTo x x xs := by
  have ha : a ∈ w := List.count_pos_iff.mp (by rw [hw.1]; omega)
  have hb : b ∈ w := List.count_pos_iff.mp (by rw [hw.2.1]; omega)
  obtain ⟨pfx, sfx, hw'⟩ := List.mem_iff_append.mp hb
  have hrot : List.IsRotated w ((sfx ++ pfx) ++ [b]) := by
    rw [hw']
    simpa [List.append_assoc] using (List.isRotated_append (l := pfx ++ [b]) (l' := sfx))
  obtain ⟨n, u, hu, hparse⟩ := splitRuns (sfx ++ pfx)
  rw [hu, List.append_assoc] at hrot
  have hne : u ≠ [] := by
    intro he
    have ham := hrot.mem_iff.mp ha
    simp [he, run, List.mem_replicate] at ham
  obtain ⟨x, xs, hflat, hchain⟩ := hparse hne n
  refine ⟨x, xs, ?_, hchain x⟩
  rw [← hflat]
  simpa [List.append_assoc, run, List.replicate_succ] using hrot.trans List.isRotated_append
end OrderA
