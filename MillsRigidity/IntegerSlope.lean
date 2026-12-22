module

public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Ring

@[expose] public section
open Filter Topology

namespace MillsRigidity

theorem integerLimit {x : ℝ} {z : ℕ → ℤ}
    (h : Tendsto (fun j => (z j : ℝ)) atTop (𝓝 x)) : ∃ k : ℤ, (k : ℝ) = x :=
  Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto h
    (Eventually.of_forall fun j => ⟨z j, rfl⟩)

/-- An asymptotically integral arithmetic progression is integral, including its intercept. -/
theorem integerSlope {a b : ℝ} (z : ℕ → ℤ)
    (h : Tendsto (fun j : ℕ => a * (j : ℝ) + b - z j) atTop (𝓝 0)) :
    (∃ s : ℤ, (s : ℝ) = a) ∧ ∃ k : ℤ, (k : ℝ) = b := by
  have hd := (tendsto_const_nhds (x := a) |>.add h).sub
    (h.comp (tendsto_add_atTop_nat 1))
  rw [add_zero, sub_zero] at hd
  obtain ⟨s, hs⟩ := integerLimit (z := fun j => z (j+1) - z j) (x := a) (by
    refine hd.congr fun j => ?_
    simp only [Function.comp_apply]
    push_cast
    ring)
  refine ⟨⟨s, hs⟩, integerLimit (z := fun j => z j - s * j) ?_⟩
  have hb := (tendsto_const_nhds (x := b)).sub h
  rw [sub_zero] at hb
  refine hb.congr fun j => ?_
  push_cast
  rw [hs]
  ring

end MillsRigidity
