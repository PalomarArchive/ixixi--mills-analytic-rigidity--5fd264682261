module

public import MillsRigidity.Basic
public import Mathlib.Algebra.Order.Round

@[expose] public section
noncomputable section
open Real Filter Topology Set

namespace MillsRigidity

/-- At all sufficiently large levels no output lies in the middle of a gap.
The threshold may depend on its relative margin. -/
def Aligned (c d u v : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, 1 ≤ j →
    δ * (c^n*u) ≤ d^j*v - c^n*u → δ * (c^n*u) ≤ c*(c^n*u) - d^j*v → False

theorem phase {c d u v : ℝ} (hc : 1 < c) (hd : 1 < d) (hu : 0 < u) (hv : 0 < v)
    (h : Aligned c d u v) :
    (∃ s : ℤ, 1 ≤ s ∧ d = c ^ s) ∧ ∃ k : ℤ, v = c ^ k * u := by
  have cp := zero_lt_one.trans hc
  have dp := zero_lt_one.trans hd
  have lc := log_pos hc
  let a := log d / log c
  let b := log (v/u) / log c
  have ha : 0 < a := div_pos (log_pos hd) lc
  let t := fun j : ℕ => a * j + b
  have ht : Tendsto t atTop atTop := tendsto_atTop_add_const_right _
    b (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have hn : Tendsto (fun j => ⌊t j⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp ht
  have hid (j n : ℕ) : d^j*v = exp ((t j - n) * log c) * (c^n*u) := by
    have hlog : (t j - n) * log c = j * log d + log (v/u) - n * log c := by
      dsimp [t,a,b]; field_simp
    rw [hlog, exp_sub, exp_add, Real.exp_nat_mul, Real.exp_nat_mul, exp_log dp,
      exp_log cp, exp_log (div_pos hv hu)]
    field_simp
  have lim : Tendsto (fun j => t j - round (t j)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    have h1 : 1 < exp (ε * log c) := Real.one_lt_exp_iff.mpr (mul_pos he lc)
    have h2 : exp ((1-ε) * log c) < c := (Real.lt_log_iff_exp_lt cp).mp (by nlinarith)
    let δ := min (exp (ε * log c) - 1) (c - exp ((1-ε) * log c))
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    filter_upwards [hn.eventually (h δ hδ), ht.eventually (eventually_ge_atTop 0),
      eventually_ge_atTop (1:ℕ)] with j hj ht0 hj1
    rw [Real.dist_eq, sub_zero]
    by_contra! hfar
    let n := ⌊t j⌋₊
    have hlow : (n:ℝ) ≤ t j := Nat.floor_le ht0
    have hhigh : t j < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have hleft := hfar.trans (round_le (t j) (n:ℤ))
    have hright := hfar.trans (round_le (t j) ((n:ℤ)+1))
    push_cast at hleft hright
    rw [abs_of_nonneg (by linarith)] at hleft
    rw [abs_of_nonpos (by linarith)] at hright
    have hp := mul_pos (pow_pos cp n) hu
    have hle : δ + 1 ≤ exp ((t j - n) * log c) := by
      refine le_trans (b := exp (ε * log c)) ?_ (exp_le_exp.mpr (by gcongr))
      linarith [show δ ≤ exp (ε * log c) - 1 from min_le_left _ _]
    have hge : exp ((t j - n) * log c) ≤ c - δ := by
      refine le_trans (b := exp ((1-ε) * log c)) (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) lc.le)) ?_
      linarith [show δ ≤ c - exp ((1-ε) * log c) from min_le_right _ _]
    apply hj j hj1
    · rw [hid j n]; change δ * (c^n*u) ≤ _ - c^n*u
      linarith only [mul_le_mul_of_nonneg_right hle hp.le]
    · rw [hid j n]; change δ * (c^n*u) ≤ c*(c^n*u) - _
      linarith only [mul_le_mul_of_nonneg_right hge hp.le]
  obtain ⟨⟨s, hs⟩, ⟨k,hk⟩⟩ := integerSlope (a := a) (b := b) (fun j => round (t j)) lim
  have recover (z : ℤ) (w : ℝ) (hw : 0 < w) (he : (z:ℝ) = log w / log c) :
      w = c^z := by
    apply Real.log_injOn_pos hw (zpow_pos cp _)
    rw [log_zpow, he, div_mul_cancel₀ _ lc.ne']
  have hs' : (0:ℝ) < s := hs.symm ▸ ha
  exact ⟨⟨s, by exact_mod_cast (show (0:ℤ) < s by exact_mod_cast hs'),
    recover s d dp hs⟩, k, (div_eq_iff hu.ne').mp (recover k (v/u) (div_pos hv hu) hk)⟩

end MillsRigidity
