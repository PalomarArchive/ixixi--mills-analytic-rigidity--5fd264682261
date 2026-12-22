module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Analytic maps preserving prime-representing constants

This file gives only the statement for Comparator. The separate Solution
proves it without importing this file. The paper treats a wider range of bases.
-/
public section

namespace MillsCertificate
/-- Classification for an arbitrary finite nonempty set of inputs, with
real input bases at least three. Tests start at the first positive index. -/
theorem analytic_product {ι : Type} [Fintype ι] [Nonempty ι]
    (c : ι → ℝ) (hc : ∀ i, 3 ≤ c i) (d : ℝ) (hd : 1 < d) (F : (ι → ℝ) → ℝ)
    (hf : AnalyticOnNhd ℝ F {x | ∀ i, 1 < x i}) :
    let W := fun b : ℝ => {x : ℝ | 1 < x ∧ ∀ n : ℕ, 1 ≤ n → Nat.Prime ⌊x ^ (b ^ n)⌋₊}
    Set.MapsTo F {x | ∀ i, x i ∈ W (c i)} (W d) ↔
      (∃ a ∈ W d, ∀ x : ι → ℝ, (∀ i, 1 < x i) → F x = a) ∨
      ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ 1 ≤ s + k ∧ d = c i ^ s ∧
        ∀ x : ι → ℝ, (∀ j, 1 < x j) → F x = (x i) ^ (c i ^ k) :=
  by sorry

end MillsCertificate
