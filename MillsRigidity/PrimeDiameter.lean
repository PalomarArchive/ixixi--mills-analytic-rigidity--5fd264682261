module

public import MillsRigidity.Basic
public import MillsRigidity.Sieve.BrunTitchmarsh
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
open Real Filter Topology Set Finset

namespace MillsRigidity

/-- A diameter bound suffices. This avoids any convention about interval endpoints. -/
theorem primeDiameter :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ H : ℝ, N ≤ H → ∀ S : Finset ℕ,
      (∀ p ∈ S, Nat.Prime p) →
      (∀ p ∈ S, ∀ q ∈ S, (p : ℝ) - q ≤ H) →
      S.card * log H ≤ 9 * H := by
  obtain ⟨N,hN,h⟩ := Cslib.NumberTheory.SelbergSieve.card_primes_Ioc_mod_le_two_add_eps
    (by norm_num : (0:ℝ) < 1)
  refine ⟨N, by linarith, fun H hH S hp hd => ?_⟩
  have hh : 1 < H := by linarith
  by_cases hne : S.Nonempty
  · let m := S.min' hne
    have hm : m ∈ S := S.min'_mem hne
    have hm1 := (hp m hm).two_le
    let r := ⌈H⌉₊ + 1
    have hr : H ≤ (r:ℝ) := by dsimp [r]; push_cast; linarith [Nat.le_ceil H]
    have hr' : (r:ℝ) ≤ 3 * H := by
      dsimp [r]; push_cast; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ H)]
    have hi := h (q := 1) le_rfl 0 (m-1) r (by simpa using hH.trans hr)
    simp only [Nat.mod_one, and_true, Nat.totient_one, Nat.cast_one, one_mul, div_one] at hi
    have hs : S ⊆ (Finset.Ioc (m-1) (m-1+r)).filter Nat.Prime := by
      intro p hps
      have hp1 : m ≤ p := S.min'_le p hps
      have hp2 : (p:ℝ) ≤ m + (⌈H⌉₊:ℝ) := by linarith [hd p hps m hm, Nat.le_ceil H]
      have hp3 : p ≤ m + ⌈H⌉₊ := by exact_mod_cast hp2
      exact mem_filter.mpr ⟨Finset.mem_Ioc.mpr (by dsimp [r]; omega), hp p hps⟩
    have hc : (S.card:ℝ) ≤ (2 + 1) * r / log r :=
      (Nat.cast_le.mpr (Finset.card_le_card hs)).trans hi
    have hb := (le_div_iff₀ (log_pos (hh.trans_le hr))).mp hc
    exact (mul_le_mul_of_nonneg_left (log_le_log (by linarith) hr)
      (Nat.cast_nonneg S.card)).trans (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul]; linarith

end MillsRigidity
