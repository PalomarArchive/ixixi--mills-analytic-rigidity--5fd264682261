module

public import MillsRigidity.Alignment
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
open Real Filter Topology Set

namespace MillsRigidity

def Regular (g : ℝ → ℝ) (u : ℝ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∃ U ∈ 𝓝 u, ∀ y ∈ U, ∀ z ∈ U,
    |g y - g z| ≤ K * |y-z| ∧ |y-z| ≤ K * |g y - g z|

/-- Strict differentiability controls pairs of points, including in the decreasing case. -/
theorem regular_of_strict {g : ℝ → ℝ} {u a : ℝ}
    (hg : HasStrictDerivAt g a u) (ha : a ≠ 0) : Regular g u := by
  have ha' := abs_pos.mpr ha
  have h := (hasDerivAtFilter_iff_isLittleO.mp hg).bound (half_pos ha')
  obtain ⟨V,hV,W,hW,hs⟩ := mem_nhds_prod_iff.mp h
  let K := max 1 (max (2*|a|) (2/|a|))
  refine ⟨K,le_max_left _ _,V ∩ W,inter_mem hV hW,fun y hy z hz => ?_⟩
  have hpair := hs (show (y,z) ∈ V ×ˢ W from ⟨hy.1,hz.2⟩)
  change ‖g y - g z - (y-z) • a‖ ≤ |a| / 2 * ‖y-z‖ at hpair
  simp only [Real.norm_eq_abs, smul_eq_mul] at hpair
  have h₁ := abs_sub_abs_le_abs_sub (g y-g z) ((y-z)*a)
  have h₂ := abs_sub_abs_le_abs_sub ((y-z)*a) (g y-g z)
  rw [abs_mul] at h₁
  rw [abs_mul, abs_sub_comm ((y-z)*a)] at h₂
  have hp := mul_nonneg (abs_nonneg (y-z)) ha'.le
  constructor
  · refine le_trans (b := 2*|a| *|y-z|) (by linarith) ?_
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _)
  · refine le_trans (b := 2/|a| *|g y-g z|) ?_
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _))
    rw [div_mul_eq_mul_div, le_div_iff₀ ha']
    linarith

theorem regular_log {f : ℝ → ℝ} {u : ℝ} (h : AnalyticAt ℝ f u)
    (hf : 1 < f u) (hd : deriv f u ≠ 0) : Regular (fun x => log (f x)) u := by
  have hp := zero_lt_one.trans hf
  exact regular_of_strict (h.hasStrictDerivAt.log hp.ne') (div_ne_zero hd hp.ne')

end MillsRigidity
