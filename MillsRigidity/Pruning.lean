module

public import MillsRigidity.Exceptional

@[expose] public section
noncomputable section
open Real Filter Topology Set

namespace MillsRigidity

private theorem dominates {a b K : ℝ} (hab : a < b) (hk : 0 < K) :
    ∀ᶠ x : ℝ in atTop, K * log x * x^a < x^b := by
  have h := (isLittleO_log_rpow_atTop (sub_pos.mpr hab)).bound
    (by positivity : 0 < 1/(2*K))
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hx hx1
  have xp := zero_lt_one.trans hx1
  simp only [Real.norm_eq_abs,abs_of_pos (log_pos hx1),
    abs_of_pos (Real.rpow_pos_of_pos xp _)] at hx
  field_simp at hx
  have hlt : K*log x < x^(b-a) := by linarith [Real.rpow_pos_of_pos xp (b-a)]
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos xp a))
  rw [← Real.rpow_add xp, sub_add_cancel]

variable {c B D : ℝ}

/-- ShortCount supplies a seed. No PNT input is necessary. -/
theorem goodSeed (hc : 20/11 ≤ c) (ht : c ≤ 3) (hd : 0 < D)
    (hb : BadParents c B D) (h : ShortCount) (N : ℝ) :
    ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ Good c B p := by
  obtain ⟨Y,hy⟩ := eventually_atTop.1 hb
  obtain ⟨x,hx,hxN,hxY,hbig,S,hS,hs⟩ :=
    ((eventually_gt_atTop (1:ℝ)).and ((eventually_ge_atTop (2*N)).and
      ((eventually_ge_atTop (2*Y)).and ((dominates
        (by linarith : c*0.19 < 2/3) (show 0 < 2048*D by positivity)).and h)))).exists
  have hp := zero_lt_one.trans hx
  have hq (q : ℕ) (a : q ∈ S) : x/2 ≤ (q:ℝ) := by
    linarith [(hs q a).2.1,rpow_le_self_of_one_le hx.le (by norm_num : (2:ℝ)/3 ≤ 1)]
  by_contra hnone
  have hbad := hy (x/2) (by linarith) S (fun q a => ⟨hq q a,by linarith [(hs q a).2.2],
    fun hg => hnone ⟨q,by linarith [hq q a],(hs q a).1,hg⟩⟩)
  have hu := hbad.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linarith : x/2 ≤ x) (by linarith)) hd.le)
  linarith only [hbig,hS,mul_le_mul_of_nonneg_left hu (log_pos hx).le]

/-- The strict exponent gap pays for all bad children and leaves at least two. -/
theorem treeFromBad (hc : 20/11 ≤ c) (ht : c ≤ 3) (hb : 0 < B) (hd : 0 < D)
    (hbad : BadParents c B D) (h : ShortCount) : Nonempty (PrimeTree c) := by
  classical
  have he : c*(c*0.19) < c-1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr ht)]
  obtain ⟨X,hX⟩ := eventually_atTop.1 hbad
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (dominates he (show 0 < 16*B*(D+1) by positivity))
  let N := max 2 (max X Y)
  let G := {p : ℕ | N ≤ p ∧ Nat.Prime p ∧ Good c B p}
  refine ⟨G,goodSeed hc ht hd hbad h N,fun _ hp => hp.2.1,16*B,by positivity,?_⟩
  intro p hp
  obtain ⟨hN,_,S,hS,hs⟩ := hp
  obtain ⟨hp2,hpX,hpY⟩ := (max_le_iff.mp hN).imp_right max_le_iff.mp
  have hp1 : 1 < (p:ℝ) := by linarith
  have pp := zero_lt_one.trans hp1
  have lp := log_pos hp1
  have hP : (p:ℝ) ≤ (p:ℝ)^c := self_le_rpow_of_one_le hp1.le (by linarith)
  let A := S.filter fun q => ¬ Good c B q
  let T := S \ A
  have ha : A ⊆ S := Finset.filter_subset _ _
  have hA := hX _ (hpX.trans hP) A (fun q a =>
    ⟨(hs q (ha a)).2.1,(hs q (ha a)).2.2.1,(Finset.mem_filter.mp a).2⟩)
  rw [← Real.rpow_mul pp.le] at hA
  have hT : (T.card:ℝ) + A.card = S.card := by
    rw [← Nat.cast_add,Finset.card_sdiff_add_card_eq_card ha]
  have hdom := hY _ hpY
  have hlin := mul_le_mul_of_nonneg_left hA (mul_pos hb lp).le
  have hpow : 1 ≤ (p:ℝ)^(c*(c*0.19)) := Real.one_le_rpow hp1.le (by nlinarith)
  have hU : (p:ℝ)^(c-1) ≤ 16*B*log p*T.card := by
    linarith only [hS,hdom,hlin,congrArg (fun z : ℝ => B*log p*z) hT,
      mul_le_mul_of_nonneg_left hpow (mul_pos hb lp).le,mul_pos hb lp]
  refine ⟨T,?_,?_,?_⟩
  · by_contra! a
    have hcard : (T.card:ℝ) ≤ 1 := by exact_mod_cast (by omega : T.card ≤ 1)
    linarith only [hU,hdom,mul_le_mul_of_nonneg_left (hcard.trans hpow) (mul_pos hb lp).le,
      show 0 ≤ B*D*log p*(p:ℝ)^(c*(c*0.19)) by positivity]
  · rw [Real.rpow_def_of_pos pp,show log p * (c-1) = c*log p-log p by ring] at hU
    exact hU
  intro q hq
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨pr,hq1,_,hq2⟩ := hs q a
  have qp := pp.trans_le (hP.trans hq1)
  have hgood : Good c B q := by
    by_contra hnot
    exact b (Finset.mem_filter.mpr ⟨a,hnot⟩)
  refine ⟨⟨hN.trans (hP.trans hq1),pr,hgood⟩,?_,?_⟩
  · simpa only [log_rpow pp] using log_le_log (rpow_pos_of_pos pp c) hq1
  · have hp' : 0 < (p+1:ℝ) := by positivity
    simpa only [log_rpow hp'] using log_lt_log (by positivity) hq2

end MillsRigidity
