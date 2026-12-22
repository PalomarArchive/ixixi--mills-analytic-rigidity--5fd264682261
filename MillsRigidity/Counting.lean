module

public import MillsRigidity.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
open Real Filter Topology Set Finset

namespace MillsRigidity

/-- A diameter bound suffices. This avoids any convention about interval endpoints. -/
def DiameterBound : Prop :=
    ∃ N : ℝ, 1 ≤ N ∧ ∀ H : ℝ, N ≤ H → ∀ S : Finset ℕ,
      (∀ p ∈ S, Nat.Prime p) →
      (∀ p ∈ S, ∀ q ∈ S, (p : ℝ) - q ≤ H) →
      S.card * log H ≤ 9 * H

/-- Floor the observations at a scale with logarithmic length at least δP. -/
theorem floorCount {N P δ K T : ℝ}
    (sieve : ∀ H : ℝ, N ≤ H → ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      (∀ p ∈ S, ∀ q ∈ S, (p : ℝ) - q ≤ H) → S.card * log H ≤ 9 * H)
    (hP : 0 ≤ δ * P) (hN : N ≤ exp (δ * P)) (hK : 1 ≤ K) (hT : δ * P ≤ T)
    (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) {f : ℕ → ℝ}
    (hf : ∀ p ∈ S, 0 ≤ f p ∧ ⌊f p⌋₊ = p)
    (hd : ∀ p ∈ S, ∀ q ∈ S, f p - f q ≤ K * exp T) :
    S.card * (δ * P) ≤ 9 * (K+1) * exp T := by
  have ht : 1 ≤ exp T := Real.one_le_exp_iff.mpr (hP.trans hT)
  have he : exp (δ * P) ≤ (K+1) * exp T :=
    (exp_le_exp.mpr hT).trans (le_mul_of_one_le_left (exp_pos _).le (by linarith))
  have hb := sieve _ (hN.trans he) S hp (by
    intro p hp q hq
    have h1 := Nat.floor_le (hf p hp).1
    have h2 := Nat.lt_floor_add_one (f q)
    rw [(hf p hp).2] at h1
    rw [(hf q hq).2] at h2
    linarith [hd p hp q hq])
  rw [mul_assoc (9:ℝ)]
  exact (mul_le_mul_of_nonneg_left (Real.le_log_iff_exp_le (by
    have : 0 < K := by linarith
    positivity) |>.mpr he) (Nat.cast_nonneg _)).trans hb

/-- Count output labels and then count input labels above each fixed output.
The exponential factors cancel exactly. -/
theorem twoScale {δ P Q R C : ℝ} (hδ : 0 < δ) (hP : 0 < P)
    (S : Finset ℕ) (f : ℕ → ℕ)
    (out : (S.image f).card * (δ * P) ≤ C * exp (Q-P))
    (fib : ∀ l ∈ S.image f, (S.filter fun q => f q = l).card * (δ * P) ≤ C * exp (R-Q)) :
    S.card * (δ * P) ^ 2 ≤ C ^ 2 * exp (R-P) := by
  have hsum := Finset.sum_le_sum fib
  rw [← Finset.sum_mul, ← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter,
      Finset.filter_true_of_mem (fun q hq => Finset.mem_image_of_mem f hq),
      Finset.sum_const, nsmul_eq_mul] at hsum
  calc
    _ = S.card * (δ * P) * (δ * P) := by ring
    _ ≤ ((S.image f).card * (C * exp (R-Q))) * (δ * P) := by gcongr
    _ = ((S.image f).card * (δ * P)) * (C * exp (R-Q)) := by ring
    _ ≤ C * exp (Q-P) * (C * exp (R-Q)) := by
      have : 0 ≤ C := nonneg_of_mul_nonneg_left (by exact le_trans (by positivity) out)
        (exp_pos _)
      gcongr
    _ = _ := by rw [show R-P = (Q-P)+(R-Q) by ring, exp_add]; ring

end MillsRigidity
