module

public import MillsRigidity.Cubes

@[expose] public section
noncomputable section
open Real Filter Topology Set

namespace MillsRigidity

/-- Place disjoint prime intervals above z³. Block i has right endpoint
z³+(i+1)z². Its entire support lies in the half-open block. -/
theorem manyBlocks (h : ShortCount) :
    ∀ᶠ z : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ z →
      ∃ S : Finset ℕ, N*z^2 ≤ 8192 * log z * S.card ∧
        ∀ q ∈ S, Nat.Prime q ∧ z^3 < (q:ℝ) ∧ (q:ℝ) ≤ z^3+N*z^2 := by
  obtain ⟨X,hX⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop X,eventually_ge_atTop (2:ℝ)] with z hz hz2
  have zp : 0 < z := by linarith
  have hs : z ≤ z^2 := by nlinarith
  have hz3 : z ≤ z^3 := by nlinarith [mul_le_mul_of_nonneg_left hs zp.le]
  have root (a : ℝ) (ha : 0 ≤ a) : (a^3) ^ ((2:ℝ)/3) = a^2 := by
    rw [← Real.rpow_natCast a 3,← Real.rpow_mul ha]; norm_num
  intro N hN
  induction N with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    push_cast at hN
    obtain ⟨A,hA,ha⟩ := ih (by linarith)
    let x := z^3 + (n+1:ℝ)*z^2
    have hl : z^3 ≤ x := by dsimp [x]; nlinarith [show 0 ≤ (n:ℝ)*z^2 by positivity]
    have hu : x ≤ 2*z^3 := by
      dsimp [x]; linarith only [mul_le_mul_of_nonneg_right hN (sq_nonneg z)]
    have xp := zp.trans_le (hz3.trans hl)
    obtain ⟨B,hB,hb⟩ := hX x (hz.trans (hz3.trans hl))
    have h1 : z^2 ≤ x ^ ((2:ℝ)/3) := by
      rw [← root z zp.le]
      exact Real.rpow_le_rpow (by positivity) hl (by norm_num)
    have h2 : x ^ ((2:ℝ)/3) < 2*z^2 := by
      have hh : x < ((4/3)*z)^3 := by linarith [show 0 < z^3 by positivity]
      have H := Real.rpow_lt_rpow xp.le hh (by norm_num : (0:ℝ) < 2/3)
      rw [root _ (by positivity)] at H
      nlinarith
    have hlog : log x ≤ 4 * log z := by
      have hx : x ≤ z^4 := by linarith [mul_le_mul_of_nonneg_right hz2 (pow_pos zp 3).le]
      simpa using log_le_log xp hx
    have hlo (q) (hq : q ∈ B) : z^3 + n*z^2 < (q:ℝ) := by
      have hh := (hb q hq).2.1
      dsimp [x] at hh h2
      linarith
    have hd : Disjoint A B := Finset.disjoint_left.mpr fun _ a b =>
      (hlo _ b).not_ge (ha _ a).2.2
    refine ⟨A ∪ B,?_,?_⟩
    · rw [Finset.card_union_of_disjoint hd]; push_cast
      linarith only [hA,h1,hB,mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg B.card)]
    · intro q hq
      push_cast
      rcases Finset.mem_union.mp hq with hq|hq
      · exact ⟨(ha q hq).1,(ha q hq).2.1,by linarith [(ha q hq).2.2,sq_nonneg z]⟩
      · exact ⟨(hb q hq).1,by linarith [hlo q hq,show 0 ≤ (n:ℝ)*z^2 by positivity],
          (hb q hq).2.2⟩

/-- The right endpoint of the last block stays inside its parent also for real c. -/
theorem blockEdge {p z c q : ℝ} (hc : 3 ≤ c) (hp : 2 ≤ p) (hz : p ≤ z)
    (he : 3 * log z = c * log p) (h₁ : z^3 < q) (h₂ : q ≤ z^3 + z / p * z^2) :
    c*log p ≤ log q ∧ log (q+1) < c*log (p+1) := by
  have pp : 0 < p := by linarith
  have zp : 0 < z := by linarith
  have qp := (pow_pos zp 3).trans h₁
  have hl := log_lt_log (pow_pos zp 3) h₁
  rw [log_pow] at hl
  push_cast at hl
  refine ⟨by linarith,?_⟩
  let a := (p+1)/p
  have ha : 1 < a := by rw [show a = (p+1)/p from rfl, lt_div_iff₀ pp]; linarith
  have ha' := zero_lt_one.trans ha
  have h3 : 1 < z^3/p := by
    rw [lt_div_iff₀ pp]
    have hz1 : 1 < z := by linarith
    have hzz := mul_lt_mul_of_pos_right hz1 (pow_pos zp 2)
    nlinarith
  have ha3 : 1 + 2/p ≤ a^3 := by
    have h : a = 1 + 1/p := by dsimp [a]; field_simp
    rw [show 2/p = 2*(1/p) by ring]
    nlinarith [sq_nonneg (a-1),show a^2 ≤ a^3 by nlinarith [mul_le_mul_of_nonneg_right ha.le (sq_nonneg a)]]
  have hb : q+1 < z^3 * a^3 := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left ha3 (pow_pos zp 3).le)
    field_simp at h₂ h3 ⊢
    linarith only [h₂,h3]
  have hout := log_lt_log (by positivity) hb
  rw [log_mul (by positivity) (by positivity), log_pow,log_pow] at hout
  push_cast at hout
  have hr := mul_le_mul_of_nonneg_right hc (log_pos ha).le
  have hid : log a = log (p+1) - log p := Real.log_div (by positivity) pp.ne'
  rw [hid] at hout hr
  linarith

end MillsRigidity

namespace MillsRigidity
variable {c : ℝ}

theorem powerChildren (h : ShortCount) (hc : 3 ≤ c) :
    ∀ᶠ p : ℕ in atTop, ∃ S : Finset ℕ, 2 ≤ S.card ∧
      exp (c*log p-log p) ≤ (16384*c)*log p*S.card ∧
      ∀ q ∈ S, Nat.Prime q ∧ p ≤ q ∧ Edge c p q := by
  obtain ⟨X,hX⟩ := eventually_atTop.1 (manyBlocks h)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (16384*c))] with p hx hp
  have hp2 : (2:ℝ) ≤ p := by linarith
  have pp : (0:ℝ) < p := by linarith
  have lp := log_pos (by linarith : (1:ℝ) < p)
  let z := exp (c*log p/3)
  have he : 3 * log z = c * log p := by unfold z; rw [log_exp]; ring
  have zp : 0 < z := exp_pos _
  have hz : (p:ℝ) ≤ z := (log_le_log_iff pp zp).mp (by nlinarith)
  have hz1 : 1 ≤ z / p := (le_div_iff₀ pp).mpr (by linarith)
  let N := ⌊z / p⌋₊
  have hn : (N:ℝ) ≤ z / p := Nat.floor_le (by positivity)
  have hn2 : z / p ≤ 2 * N := by
    have h1 : 1 ≤ N := Nat.le_floor (by simpa using hz1)
    have h1' : (1:ℝ) ≤ N := by exact_mod_cast h1
    have hu : z / p < (N:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  obtain ⟨S,hS,hs⟩ := hX z (hx.trans hz) N
    (hn.trans (div_le_self zp.le (by linarith)))
  have heq : exp (c*log p - log p) = z^3 / p := by
    rw [exp_sub,exp_log pp, ← he,show (3:ℝ) = (3:ℕ) by norm_num, exp_nat_mul,exp_log zp]
  have hlo : z^3 / p ≤ 16384*c*log p*S.card := by
    calc
      _ = (z/p)*z^2 := by ring
      _ ≤ 2*N*z^2 := by gcongr
      _ ≤ _ := by
        have hlog : log z ≤ c*log p := by nlinarith
        linarith only [hS,mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg S.card)]
  have hpow : (p:ℝ)^3 ≤ z^3 := by gcongr
  refine ⟨S,?_,by rwa [heq],?_⟩
  · by_contra! hn'
    have hcard : (S.card:ℝ) ≤ 1 := by exact_mod_cast (by omega : S.card ≤ 1)
    have hs2 : (p:ℝ)^2 ≤ z^3 / p := (le_div_iff₀ pp).mpr (by linarith)
    have hp' := mul_lt_mul_of_pos_right hp pp
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos pp)
      (show 0 ≤ 16384*c by linarith)
    linarith only [hs2,hlo,hp',hlog,hc,mul_le_mul_of_nonneg_left hcard
      (show 0 ≤ 16384*c*log p by exact mul_nonneg (by linarith) lp.le)]
  intro q hq
  obtain ⟨pr,hq1,hq2⟩ := hs q hq
  have hsq : (p:ℝ) ≤ (p:ℝ)^2 := by nlinarith
  have hpq : (p:ℝ) ≤ q := by nlinarith [mul_le_mul_of_nonneg_left hsq pp.le]
  exact ⟨pr,by exact_mod_cast hpq,blockEdge hc hp2 hz he hq1
    (hq2.trans (by gcongr))⟩

def treeOfCount (h : ShortCount) (hc : 3 ≤ c) : PrimeTree c := by
  let N := (eventually_atTop.1 (powerChildren h hc)).choose
  have he := (eventually_atTop.1 (powerChildren h hc)).choose_spec
  refine ⟨{p | N ≤ p ∧ Nat.Prime p}, Nat.exists_infinite_primes N,
    fun _ hp => hp.2, 16384*c, by linarith, ?_⟩
  intro p hp
  obtain ⟨S,hS,hc',hs⟩ := he p hp.1
  exact ⟨S,hS,hc',fun q hq => ⟨⟨hp.1.trans (hs q hq).2.1,(hs q hq).1⟩,(hs q hq).2.2⟩⟩

end MillsRigidity
