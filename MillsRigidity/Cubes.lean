module

public import MillsRigidity.Cases

@[expose] public section
noncomputable section
open Real Filter Topology Set

namespace MillsRigidity

/-- A quantitative version of the short-interval input for the cubic case. -/
def ShortCount : Prop :=
  ∀ᶠ x : ℝ in atTop, ∃ S : Finset ℕ,
    x ^ ((2:ℝ)/3) ≤ 2048 * log x * S.card ∧
    ∀ q ∈ S, Nat.Prime q ∧ x - x ^ ((2:ℝ)/3)/2 ≤ (q:ℝ) ∧ (q:ℝ) ≤ x

theorem cubeChildren (h : ShortCount) :
    ∀ᶠ p : ℕ in atTop, ∃ S : Finset ℕ, 2 ≤ S.card ∧
      exp (3*log p-log p) ≤ 12288 * log p * S.card ∧
      ∀ q ∈ S, Nat.Prime q ∧ p ≤ q ∧ Edge 3 p q := by
  obtain ⟨X,hX⟩ := eventually_atTop.1 h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (12289:ℝ))] with p hx hp
  have pp : (0:ℝ) < p := by linarith
  have hp1 : (1:ℝ) < p := by linarith
  have hsq : (p:ℝ)+1 ≤ (p:ℝ)^2 := by nlinarith
  have hcube : (p:ℝ) ≤ (p:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_left hsq pp.le]
  let x := ((p:ℝ)+1)^3 - 2
  have hxl : (p:ℝ)^3 ≤ x := by dsimp [x]; nlinarith
  have hxu : x ≤ ((p:ℝ)+1)^3 := by dsimp [x]; linarith
  have xp := pp.trans_le (hcube.trans hxl)
  have root (t : ℝ) (ht : 0 ≤ t) : (t^3) ^ ((2:ℝ)/3) = t^2 := by
    rw [← Real.rpow_natCast t 3,← Real.rpow_mul ht]; norm_num
  have h₁ : (p:ℝ)^2 ≤ x ^ ((2:ℝ)/3) := by
    rw [← root p pp.le]
    exact Real.rpow_le_rpow (by positivity) hxl (by norm_num)
  have h₂ : x ^ ((2:ℝ)/3) ≤ ((p:ℝ)+1)^2 := by
    rw [← root (p+1) (by positivity)]
    exact Real.rpow_le_rpow xp.le hxu (by norm_num)
  obtain ⟨S,hS,hs⟩ := hX x (hx.trans (hcube.trans hxl))
  have hlog : log x ≤ 6 * log p := by
    have h1 := log_le_log xp hxu
    have h2 := log_le_log (by positivity) hsq
    rw [log_pow] at h1 h2
    push_cast at h1 h2
    linarith
  have hl : (p:ℝ)^2 ≤ 12288 * log p * S.card :=
    (h₁.trans hS).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  refine ⟨S,?_,?_,fun q hq => ?_⟩
  · by_contra! hn
    have hcard : (S.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : S.card ≤ 1)
    have hbound := mul_le_mul_of_nonneg_left hcard
      (show 0 ≤ 12288 * log p from mul_nonneg (by norm_num) (log_pos hp1).le)
    nlinarith [Real.log_le_sub_one_of_pos pp]
  · rw [show 3 * log p - log p = (2:ℕ)*log p by push_cast; ring,exp_nat_mul,exp_log pp]
    exact hl
  obtain ⟨pr,hlo,hhi⟩ := hs q hq
  have hq0 : (0:ℝ) < q := by exact_mod_cast pr.pos
  have hq1 : (p:ℝ)^3 ≤ (q:ℝ) := by dsimp [x] at hlo h₂; nlinarith
  have hq2 : (q:ℝ)+1 < ((p:ℝ)+1)^3 := by dsimp [x] at hhi; linarith
  refine ⟨pr,by exact_mod_cast hcube.trans hq1,?_,?_⟩
  · simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by positivity) hq1
  · simpa only [log_pow,Nat.cast_ofNat] using log_lt_log (by positivity) hq2

def cubeTreeOfCount (h : ShortCount) : PrimeTree 3 := by
  let N := (eventually_atTop.1 (cubeChildren h)).choose
  have he := (eventually_atTop.1 (cubeChildren h)).choose_spec
  refine ⟨{p | N ≤ p ∧ Nat.Prime p}, ?_, fun _ hp => hp.2, 12288, by norm_num, ?_⟩
  · exact Nat.exists_infinite_primes N
  · intro p hp
    obtain ⟨S,hS,hc,hs⟩ := he p hp.1
    refine ⟨S,hS,hc,fun q hq => ?_⟩
    exact ⟨⟨hp.1.trans (hs q hq).2.1,(hs q hq).1⟩,(hs q hq).2.2⟩

end MillsRigidity
