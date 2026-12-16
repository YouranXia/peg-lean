import Iterate
import Mathlib.Topology.UniformSpace.UniformApproximation

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

open Filter Topology

variable {d : ℝ}

/-- In the positive cone the Gram matrix is increasing in each index. -/
lemma gramSeq_le (hd : 0 < d) {i j k : ℕ} (hi : k ≤ i) (hj : k ≤ j) :
    gramSeq d k k ≤ gramSeq d i j := by
  apply (gramSeq_up hd k hi).trans
  rw [gramSeq_swap d k i]
  exact gramSeq_up hd i hj

lemma gramSeq_bdd (hd : 1 ≤ d) :
    BddAbove (range fun i ↦ gramSeq d i i) :=
  ⟨1, by rintro _ ⟨i,rfl⟩; exact gramSeq_bound hd i i⟩

lemma odd_uniform_cauchy (hd : 1 ≤ d) :
    UniformCauchySeqOn (oddDens d) atTop (Icc 0 d) := by
  have hp : 0 < d := by linarith
  let S := ⨆ i, gramSeq d i i
  have ht : Tendsto (fun n ↦ gramSeq d n n) atTop (𝓝 S) :=
    tendsto_atTop_ciSup (gramSeq_diag hp) (gramSeq_bdd hd)
  have hb : ∀ n, gramSeq d n n ≤ S := fun n ↦ le_ciSup (gramSeq_bdd hd) n
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε he
  obtain ⟨k,hk⟩ := eventually_atTop.1 (ht.eventually
    (lt_mem_nhds (show S-ε^2/4 < S by nlinarith)))
  refine ⟨k,?_⟩
  intro i hi j hj x hx
  have h₁ : S-ε^2/4 < gramSeq d i j := (hk k le_rfl).trans_le (gramSeq_le hp hi hj)
  have h₂ : (oddDens d i x-oddDens d j x)^2 < ε^2 := by
    linarith only [oddDens_diff hp hx i j,hb i,hb j,h₁]
  rw [Real.dist_eq]
  nlinarith only [h₂,sq_abs (oddDens d i x-oddDens d j x),he,abs_nonneg
    (oddDens d i x-oddDens d j x)]

lemma odd_limit (hd : 1 ≤ d) :
    ∃ g : ℝ → ℝ, Continuous g ∧ TendstoUniformlyOn (oddDens d) g atTop (Icc 0 d) := by
  let clip := fun x : ℝ ↦ max 0 (min d x)
  have hc : ∀ x, clip x ∈ Icc 0 d := fun x ↦
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hid : ∀ x ∈ Icc 0 d, clip x = x := by
    intro x hx
    exact (max_eq_right (le_min (by linarith) hx.1)).trans (min_eq_right hx.2)
  have hu := odd_uniform_cauchy hd
  choose g hg using fun x : ℝ ↦
    cauchySeq_tendsto_of_complete (hu.cauchySeq (hc x))
  have htu := hu.tendstoUniformlyOn_of_tendsto (f:=g) (by
    intro x hx
    have ht := hg x
    simpa only [hid x hx] using ht)
  have hco := htu.continuousOn
    (Eventually.frequently (Eventually.of_forall fun n ↦ (oddDens_c d n).continuousOn))
  have hc' : Continuous clip := by unfold clip;fun_prop
  refine ⟨fun x ↦ g (clip x),hco.comp_continuous hc' hc,?_⟩
  exact hu.tendstoUniformlyOn_of_tendsto (by
    intro x hx
    rw [hid x hx]
    simpa only [hid x hx] using hg x)

lemma ratio_limit (hd : 1 ≤ d) :
    ∃ R : ℝ, 1 ≤ R ∧ Tendsto (ratio d) atTop (𝓝 R) := by
  have hb : BddAbove (range (ratio d)) := by
    refine ⟨4,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (ratio_bounds hd n).2
  exact ⟨_,(ratio_bounds hd 0).1.trans (le_ciSup hb 0),
    tendsto_atTop_ciSup (ratio_mono (by linarith)) hb⟩

lemma oddDens_eq (d : ℝ) (i : ℕ) (y : ℝ) :
    oddDens d i y = mass (2*i+1) d y / denom (2*i) d := by
  unfold oddDens smooth evenDens
  rw [intervalIntegral.integral_div,mass]

lemma odd_mass (hd : 1 ≤ d) (i : ℕ) :
    1 ≤ ∫ x in (0:ℝ)..d, oddDens d i x := by
  simp_rw [oddDens_eq]
  rw [intervalIntegral.integral_div]
  exact (one_le_div (denom_pos _ (by linarith : 0 < d))).mpr (denom_up hd _)

#print axioms odd_limit
#print axioms ratio_limit
end
end Slit
