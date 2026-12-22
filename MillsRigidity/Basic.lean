module

public import MillsRigidity.IntegerSlope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology Set

namespace MillsRigidity

/-- Level zero is deliberately omitted. -/
def W (c : ℝ) : Set ℝ :=
  {x | 1 < x ∧ ∀ n : ℕ, 1 ≤ n → Nat.Prime ⌊x ^ (c ^ n)⌋₊}

/-- The same set in logarithmic coordinates. -/
def L (c : ℝ) : Set ℝ :=
  {u | 0 < u ∧ ∀ n : ℕ, 1 ≤ n → Nat.Prime ⌊exp (c ^ n * u)⌋₊}

variable {c d u x : ℝ}

@[simp] theorem exp_mem_W : exp u ∈ W c ↔ u ∈ L c := by
  simp only [W, L, mem_ofPred, Real.one_lt_exp_iff, ← Real.exp_mul, mul_comm u]

theorem log_mem_L (h : x ∈ W c) : log x ∈ L c :=
  exp_mem_W.mp (by rw [exp_log (zero_lt_one.trans h.1)]; exact h)

theorem level_one (h : u ∈ L c) : log 2 ≤ c * u := by
  have hp := h.2 1 le_rfl
  rw [pow_one] at hp
  have hl : (2 : ℝ) ≤ ⌊exp (c * u)⌋₊ := by exact_mod_cast hp.two_le
  exact (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mpr
    (hl.trans (Nat.floor_le (exp_pos _).le))

theorem lower_bound (hc : 1 < c) (h : x ∈ W c) : (2:ℝ) ^ (1 / c) ≤ x := by
  rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← Real.le_log_iff_exp_le (zero_lt_one.trans h.1),
    ← mul_div_assoc, mul_one, div_le_iff₀ (zero_lt_one.trans hc), mul_comm]
  exact level_one (log_mem_L h)

theorem forward (hc : 1 < c) (h : u ∈ L c) (a : ℕ) : c ^ a * u ∈ L c := by
  refine ⟨mul_pos (pow_pos (zero_lt_one.trans hc) _) h.1, fun n hn => ?_⟩
  rw [← mul_assoc, ← pow_add]
  exact h.2 _ (by omega)

theorem shift (hc : 1 < c) {s k : ℤ} (hs : 1 ≤ s) (hk : 1 ≤ s + k)
    (h : u ∈ L c) : c ^ k * u ∈ L (c ^ s) := by
  have cp := zero_lt_one.trans hc
  refine ⟨mul_pos (by positivity) h.1, fun j hj => ?_⟩
  have hj' : 1 ≤ (j : ℤ) := by omega
  have hn : 1 ≤ s * j + k := by nlinarith
  rw [← mul_assoc, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ cp.ne']
  have he := h.2 (s * j + k).toNat (by omega)
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)] at he
  exact he

theorem sufficient (hc : 1 < c) {s k : ℤ} (hs : 1 ≤ s) (hk : 1 ≤ s + k)
    (h : x ∈ W c) : x ^ (c ^ k) ∈ W (c ^ s) := by
  rw [rpow_def_of_pos (zero_lt_one.trans h.1), mul_comm, exp_mem_W]
  exact shift hc hs hk (log_mem_L h)

/-- Testing level one on *all* inputs rules out an extra backwards shift. -/
theorem firstLevel (hc : 1 < c) (hne : (L c).Nonempty) {s k : ℤ}
    (h : ∀ u ∈ L c, c ^ k * u ∈ L (c ^ s)) : 1 ≤ s + k := by
  have cp := zero_lt_one.trans hc
  by_contra! hbad
  have hzero (v : ℝ) (hv : v ∈ L c) : Nat.Prime ⌊exp v⌋₊ := by
    have h₁ := (h _ (forward hc hv (-(s+k)).toNat)).2 1 le_rfl
    rw [pow_one, ← mul_assoc, ← mul_assoc, ← zpow_add₀ cp.ne', ← zpow_natCast,
      Int.toNat_of_nonneg (by omega), ← zpow_add₀ cp.ne', add_neg_cancel, zpow_zero,
      one_mul] at h₁
    exact h₁
  have back (v : ℝ) (hv : v ∈ L c) : c⁻¹ * v ∈ L c := by
    refine ⟨mul_pos (inv_pos.mpr cp) hv.1, fun n hn => ?_⟩
    obtain _ | n := n
    · omega
    rw [pow_succ, mul_assoc, mul_inv_cancel_left₀ cp.ne']
    by_cases hn' : n = 0
    · simpa [hn'] using hzero v hv
    exact hv.2 n (by omega)
  obtain ⟨v,hv⟩ := hne
  have iter (n : ℕ) : (c⁻¹)^n * v ∈ L c := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ', mul_assoc]; exact back _ ih
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr cp).le
    (inv_lt_one_of_one_lt₀ hc)).mul_const v).const_mul c
  rw [zero_mul, mul_zero] at lim
  exact (not_lt.mpr (le_of_tendsto_of_tendsto tendsto_const_nhds lim
    (Eventually.of_forall fun n => level_one (iter n)))) (log_pos (by norm_num))

end MillsRigidity
