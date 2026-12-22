/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- Adapted for MillsRigidity from cslib-frontier 3d94854f2eb15385c6d24ca9e00f36be3abea1c5.
-- Changes include mathlib compatibility, imports and explicit cast proofs.

public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Int.CardIntervalMod

/-!
# Residue-Class Counting in Integer Intervals

This module provides the elementary interval residue-class counting bound
`card_Ioc_mod_eq_abs_sub_le` shared between the prime-in-progression and twin-prime sieve
modules.

## Main results

* `Cslib.NumberTheory.card_Ioc_mod_eq_abs_sub_le`:
  `|#{n ∈ (M, M + N] | n % d = r % d} - N / d| ≤ 1` for all `d ≥ 1`.
-/

public section

namespace Cslib.NumberTheory

open Finset

/-- Remainder bound for counting integers in `(M, M + N]` congruent to `r` modulo `d ≥ 1`. -/
theorem card_Ioc_mod_eq_abs_sub_le (M N r : ℕ) {d : ℕ} (hd : 0 < d) :
    |(((Ioc M (M + N)).filter (fun n => n % d = r % d)).card : ℝ) - (N : ℝ) / d| ≤ 1 := by
  let a : ℚ := ((M : ℚ) - r) / d
  let b : ℚ := (((M + N : ℕ) : ℚ) - r) / d
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hab : a ≤ b := div_le_div_of_nonneg_right (by push_cast; linarith) hdq.le
  have hdiff : b - a = (N : ℚ) / d := by dsimp only [a, b]; push_cast; ring
  have hcard : (((Ioc M (M + N)).filter (fun n => n % d = r % d)).card : ℚ) =
      (⌊b⌋ : ℚ) - ⌊a⌋ := by
    have h := Nat.Ioc_filter_modEq_card M (M + N) hd r
    rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hab))] at h
    exact_mod_cast h
  have hq : |(((Ioc M (M + N)).filter (fun n => n % d = r % d)).card : ℚ) - (N : ℚ) / d| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [Int.floor_le b, Int.lt_floor_add_one a],
      by linarith [Int.floor_le a, Int.lt_floor_add_one b]⟩
  rw [abs_sub_le_iff] at hq ⊢
  have h₁ := (Rat.cast_le (K := ℝ)).mpr hq.1
  have h₂ := (Rat.cast_le (K := ℝ)).mpr hq.2
  push_cast at h₁ h₂
  exact ⟨h₁,h₂⟩

end Cslib.NumberTheory
