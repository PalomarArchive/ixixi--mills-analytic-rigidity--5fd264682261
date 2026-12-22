/-
Adapted from Skyler Niedzielski, rh-lab-mills, MillsUncond/PrimeIntervalScaled.lean
(36de9012904ae207add5febbd9c120a1a64f20f5), based on Tomas Ortega's Sidon.
Apache-2.0, see third_party/Apache-2.0.txt.
Modification: retain a positive fraction of the smoothed mass and bound the
contribution of each prime to prove a cardinality lower bound.
-/
module

public import MillsRigidity.Blocks
public import MillsRigidity.Kernel
public import MillsUncond.PrimeIntervalScaled

@[expose] public section
noncomputable section
open Filter Topology RiemannGaussian Sidon MillsUncond

namespace MillsRigidity

theorem many_primes_scaled {κ : ℝ} (hκ : 0 < κ)
    (hweight : Tendsto primeDetectorZeroWeight atTop (𝓝 0)) :
    ∀ᶠ x : ℝ in atTop, ∃ S : Finset ℕ,
      κ * x ^ ((2 : ℝ) / 3) ≤ 8 * Real.log x * S.card ∧
      ∀ p ∈ S, Nat.Prime p ∧
        x - 128 * κ * x ^ ((2 : ℝ) / 3) ≤ (p : ℝ) ∧ (p : ℝ) ≤ x := by
  let M : ℝ := ∑' ρ : NontrivialZetaZero,
    (analyticZetaZeroMultiplicity ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2
  have hw := hweight.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  have hhi := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 13 / 75)).const_mul
    (2 ^ 128 * M / κ ^ 128)).eventually (Iio_mem_nhds (by simp : (2 ^ 128 * M / κ ^ 128) * (0 : ℝ) < 1 / 16))
  have hv := (tendsto_primeDetectorStep.const_mul (Real.pi ^ 2 / 6 / κ ^ 2)).eventually
    (Iio_mem_nhds (by simp : (Real.pi ^ 2 / 6 / κ ^ 2) * (0 : ℝ) < 1 / 16))
  have hs : Tendsto (fun x => 128 * stepK κ x) atTop (𝓝 0) := by
    have h := tendsto_primeDetectorStep.const_mul (128 * κ)
    rw [mul_zero] at h
    refine h.congr (fun x => ?_)
    unfold stepK
    ring
  have hstep := hs.eventually (Iio_mem_nhds
    (lt_min (Real.log_pos (by norm_num : (1 : ℝ) < 2)) zero_lt_one))
  have hlog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  have hnp := eventually_nonprimeKernel_error_lt 127 (by positivity : (0 : ℝ) < κ / 16)
  filter_upwards [hw, hhi, hv, hstep, hlog, hnp, eventually_gt_atTop (1 : ℝ)]
    with x hw hhi hv hstep hlog hnp hx1
  have hx : 0 < x := zero_lt_one.trans hx1
  have hh : 0 < stepK κ x := stepK_pos hκ hx
  have hT : 0 < primeDetectorHeight x := primeDetectorHeight_pos hx
  have hspos : 0 < scaleK κ x := mul_pos hx (pow_pos hh _)
  have ht : 0 ≤ timeK κ x := by
    unfold timeK
    have hstep1 := hstep.trans_le (min_le_right _ _)
    linarith
  have hmain : scaleK κ x / 2 ≤
      Real.exp (timeK κ x) * (Real.exp (stepK κ x) - 1) ^ 128 := by
    calc
      _ = (x / 2) * stepK κ x ^ 128 := by unfold scaleK; ring
      _ ≤ _ := exponential_mainTerm_lower_bound_at_log 128 hx hh.le
        (hstep.le.trans (min_le_left _ _))
  have hlo : 2 * x * stepK κ x ^ 128 * primeDetectorZeroWeight x < scaleK κ x / 8 := by
    calc
      _ = (2 * scaleK κ x) * primeDetectorZeroWeight x := by unfold scaleK; ring
      _ < (2 * scaleK κ x) * (1 / 16) := mul_lt_mul_of_pos_left hw (by positivity)
      _ = _ := by ring
  have hhibound : (x * 2 ^ 128 / primeDetectorHeight x ^ 126) * M < scaleK κ x / 16 := by
    rw [highK_eq hκ hx]
    have hhi' : (2 ^ 128 * M / κ ^ 128) * x ^ ((-13 : ℝ) / 75) < 1 / 16 := by
      simpa only [neg_div] using hhi
    calc
      _ < scaleK κ x * (1 / 16) := mul_lt_mul_of_pos_left hhi' hspos
      _ = _ := by ring
  have hvbound : (Real.pi ^ 2 / 6) * stepK κ x ^ 126 < scaleK κ x / 16 := by
    rw [trivialK_eq hκ hx]
    have hv' : (Real.pi ^ 2 / 6 / κ ^ 2) * x ^ ((-1 : ℝ) / 3) < 1 / 16 := hv
    calc
      _ < scaleK κ x * (1 / 16) := mul_lt_mul_of_pos_left hv' hspos
      _ = _ := by ring
  have hnpbound : stepK κ x ^ 127 * nonprimeMangoldtMass ⌊x⌋₊ < scaleK κ x / 16 := by
    have hk : 0 < κ ^ 127 := pow_pos hκ _
    calc
      _ = κ ^ 127 * ((x ^ ((-1 : ℝ) / 3)) ^ 127 * nonprimeMangoldtMass ⌊x⌋₊) := by
        unfold stepK primeDetectorStep; ring
      _ < κ ^ 127 * (κ / 16 * x * (x ^ ((-1 : ℝ) / 3)) ^ (127 + 1)) :=
        mul_lt_mul_of_pos_left hnp hk
      _ = _ := by unfold scaleK stepK primeDetectorStep; ring
  obtain ⟨S,hS,hbound⟩ := detector_upper hx1 hh (windowK κ x)
  have hm := smoothed_detector_lower_estimate 126 hT hh.le ht
  simp only [show 126 + 2 = 128 from rfl,Nat.cast_ofNat,windowK,Real.exp_log hx] at hm
  have hsufficient : scaleK κ x / 8 ≤ stepK κ x ^ 127 * (Real.log x * S.card) := by
    unfold primeDetectorZeroWeight at hlo
    dsimp only [M] at hhibound
    linarith only [hm, hmain, hlo, hhibound, hvbound, hnpbound, hbound, hspos]
  refine ⟨S,?_,?_⟩
  · rw [← mul_stepK_eq (κ := κ) hx]
    apply le_of_mul_le_mul_left _ (pow_pos hh 127)
    unfold scaleK at hsufficient
    rw [show 128 = 127 + 1 from rfl, pow_succ] at hsufficient
    linarith only [hsufficient]
  intro p hp
  obtain ⟨hprime,hlower,hupper⟩ := hS p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hple : (p : ℝ) ≤ x := (Real.log_le_log_iff hp0 hx).mp hupper
  have hplower : Real.exp (timeK κ x) ≤ (p : ℝ) := by
    simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr hlower
  have hnear : x - 128 * κ * x ^ ((2 : ℝ) / 3) ≤ Real.exp (timeK κ x) := by
    have he := Real.add_one_le_exp (-128 * stepK κ x)
    have hm := mul_le_mul_of_nonneg_left he hx.le
    have hexp : Real.exp (timeK κ x) = x * Real.exp (-128 * stepK κ x) := by
      unfold timeK
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hx]
      simp only [neg_mul]
    rw [hexp]
    have hxs := mul_stepK_eq (κ := κ) hx
    linarith only [hm, hxs]
  exact ⟨hprime, hnear.trans hplower, hple⟩

theorem shortCount : ShortCount := by
  obtain ⟨K,hK,T₀,hdensity⟩ := exists_uniformZetaZeroDensity
  have hweight : Tendsto primeDetectorZeroWeight atTop (𝓝 0) := by
    unfold primeDetectorZeroWeight primeDetectorHeight
    exact tendsto_zetaZeroWeight_seventeen_fiftieths_of_density
      (by norm_num : (0 : ℝ) ≤ 23 / 8) hK.le (by norm_num : (23 : ℝ) / 8 < 50 / 17) hdensity
  filter_upwards [many_primes_scaled (by norm_num : (0:ℝ) < 1/256) hweight] with x hx
  obtain ⟨S,hs,he⟩ := hx
  refine ⟨S,by linarith only [hs],fun q hq => ?_⟩
  obtain ⟨hp,hl,hu⟩ := he q hq
  exact ⟨hp,by linarith only [hl],hu⟩

noncomputable def cubeTree : PrimeTree 3 := cubeTreeOfCount shortCount

theorem millsMaps {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Set.Ioi 1)) :
    Set.MapsTo f (W 3) (W 3) ↔
      (∃ a ∈ W 3, ∀ x : ℝ, 1 < x → f x = a) ∨
      ∃ k : ℕ, ∀ x : ℝ, 1 < x → f x = x ^ ((3:ℝ)^k) :=
  selfMaps (by norm_num) cubeTree hf

end MillsRigidity

namespace MillsRigidity
variable {ι : Type*} [Fintype ι]

/-- No number-theoretic hypothesis remains for real input bases at least three. -/
theorem product_ge_three {c : ι → ℝ} {d : ℝ} {F : (ι → ℝ) → ℝ}
    (hc : ∀ i, 3 ≤ c i) (hd : 1 < d) (hF : AnalyticOnNhd ℝ F (Box 1)) :
    Set.MapsTo F (Grid (fun i => W (c i))) (W d) ↔
      (∃ b ∈ W d, ∀ x ∈ Box 1, F x = b) ∨
      ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ 1 ≤ s+k ∧ d = c i ^ s ∧
        ∀ x ∈ Box 1, F x = (x i) ^ (c i ^ k) :=
  productClassification (fun i => by linarith [hc i]) hd
    (fun i => treeOfCount shortCount (hc i)) hF

end MillsRigidity
