module

public import MillsRigidity.Pruning
public import MillsRigidity.Detector

@[expose] public section
noncomputable section
open Set

namespace MillsRigidity

/-- Only the estimate for disjoint exceptional intervals is supplied externally. -/
theorem extendedTree (h : ExceptionalIntervals) {c : ℝ} (hc : 20/11 ≤ c) :
    Nonempty (PrimeTree c) := by
  rcases le_total 3 c with ht|ht
  · exact ⟨treeOfCount shortCount ht⟩
  obtain ⟨B,D,hb,hd,hbad⟩ := badParents hc ht h
  exact treeFromBad hc ht hb hd hbad shortCount

theorem product_ge_twenty_elevenths {ι : Type*} [Fintype ι]
    {c : ι → ℝ} {d : ℝ} {F : (ι → ℝ) → ℝ}
    (h : ExceptionalIntervals) (hc : ∀ i, 20/11 ≤ c i)
    (hd : 1 < d) (hF : AnalyticOnNhd ℝ F (Box 1)) :
    MapsTo F (Grid (fun i => W (c i))) (W d) ↔
      (∃ b ∈ W d, ∀ x ∈ Box 1, F x = b) ∨
      ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ 1 ≤ s+k ∧ d = c i ^ s ∧
        ∀ x ∈ Box 1, F x = (x i) ^ (c i ^ k) :=
  productClassification (fun i => by linarith [hc i]) hd
    (fun i => Classical.choice (extendedTree h (hc i))) hF

theorem no_cubeRoot_self : ¬ MapsTo (fun x : ℝ => x ^ (1 / (3:ℝ))) (W 3) (W 3) :=
  cubeRoot_fails cubeTree

theorem from_three_to_two {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Ioi 1))
    (hm : MapsTo f (W 3) (W 2)) : ∃ a ∈ W 2, ∀ x : ℝ, 1 < x → f x = a :=
  three_to_two cubeTree hf hm

theorem from_two_to_three (h : ExceptionalIntervals) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioi 1)) (hm : MapsTo f (W 2) (W 3)) :
    ∃ a ∈ W 3, ∀ x : ℝ, 1 < x → f x = a :=
  two_to_three (Classical.choice (extendedTree h (by norm_num))) hf hm

end MillsRigidity
