module

public import MillsRigidity.SeveralVariables

@[expose] public section
noncomputable section
open Real Filter Topology Set

namespace MillsRigidity

theorem selfMaps {c : ℝ} (hc : 1 < c) (T : PrimeTree c)
    {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Ioi 1)) :
    MapsTo f (W c) (W c) ↔
      (∃ a ∈ W c, ∀ x : ℝ, 1 < x → f x = a) ∨
      ∃ k : ℕ, ∀ x : ℝ, 1 < x → f x = x ^ (c^k) := by
  rw [classification hc hc T hf]
  refine or_congr_right ⟨?_,?_⟩
  · rintro ⟨s,k,_,hk,he,h⟩
    have hs : s = 1 := (zpow_right_strictMono₀ hc).injective (by simpa using he.symm)
    refine ⟨k.toNat,?_⟩
    simpa only [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ k)] using h
  · rintro ⟨k,h⟩
    exact ⟨1,k,le_rfl,by omega,by simp,by simpa using h⟩

theorem cubeRoot_nine : MapsTo (fun x : ℝ => x ^ (1 / (3:ℝ))) (W 3) (W 9) := by
  intro x hx
  simpa only [zpow_neg_one, one_div, show (3:ℝ) ^ (2:ℤ) = 9 by norm_num] using
    sufficient (by norm_num : (1:ℝ) < 3) (s := 2) (k := -1) (by norm_num) (by norm_num) hx

theorem cubeRoot_fails (T : PrimeTree 3) :
    ¬ MapsTo (fun x : ℝ => x ^ (1 / (3:ℝ))) (W 3) (W 3) := by
  intro h
  have ng := firstLevel (by norm_num : (1:ℝ) < 3)
    ((T.branches (by norm_num)).1.mono T.in_L) (s := 1) (k := -1) (by
      intro u hu
      have hh := h (exp_mem_W.mpr hu)
      change exp u ^ (1 / (3:ℝ)) ∈ W 3 at hh
      rw [← Real.exp_mul, exp_mem_W, mul_comm, one_div] at hh
      simpa using hh)
  omega

theorem incompatible {c d : ℝ} (hc : 1 < c) (hd : 1 < d) (T : PrimeTree c)
    (h : ∀ s : ℤ, 1 ≤ s → d ≠ c^s)
    {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Ioi 1)) (hm : MapsTo f (W c) (W d)) :
    ∃ a ∈ W d, ∀ x : ℝ, 1 < x → f x = a := by
  rcases (classification hc hd T hf).mp hm with ha|⟨s,_,hs,_,he,_⟩
  · exact ha
  · exact (h s hs he).elim

theorem three_to_two (T : PrimeTree 3)
    {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Ioi 1)) (hm : MapsTo f (W 3) (W 2)) :
    ∃ a ∈ W 2, ∀ x : ℝ, 1 < x → f x = a := by
  refine incompatible (by norm_num) (by norm_num) T ?_ hf hm
  intro s hs
  have h := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 3) hs
  norm_num at h
  linarith

theorem two_to_three (T : PrimeTree 2)
    {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Ioi 1)) (hm : MapsTo f (W 2) (W 3)) :
    ∃ a ∈ W 3, ∀ x : ℝ, 1 < x → f x = a := by
  refine incompatible (by norm_num) (by norm_num) T ?_ hf hm
  intro s hs
  by_cases h : s = 1
  · norm_num [h]
  have hb := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2 ≤ s)
  norm_num at hb
  linarith

end MillsRigidity
