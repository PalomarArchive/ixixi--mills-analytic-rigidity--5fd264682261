module

public import MillsRigidity.Packing

@[expose] public section
noncomputable section
open Real Filter Topology Set

namespace MillsRigidity

/-- Four dyadic ranges cover all starts from parents of comparable size. -/
private theorem widen {X B D : ℝ} (hp : 0 < X) (hd : 0 < D)
    (h : ∀ Y ≥ X, ∀ (S : Finset ℕ) (n : ℕ → ℕ),
      (∀ p ∈ S, Y ≤ n p ∧ (n p:ℝ) ≤ 2*Y ∧ ¬ Rich B (n p)) →
      (∀ p ∈ S, ∀ q ∈ S, p < q → (n p:ℝ) + (n p:ℝ) ^ (0.45:ℝ) < n q) →
      (S.card:ℝ) ≤ D * Y ^ (0.19:ℝ)) (k : ℕ) (S : Finset ℕ) (n : ℕ → ℕ)
    (hw : ∀ p ∈ S, X ≤ n p ∧ (n p:ℝ) ≤ 2^k*(2*X) ∧ ¬ Rich B (n p))
    (hs : ∀ p ∈ S, ∀ q ∈ S, p < q → (n p:ℝ) + (n p:ℝ) ^ (0.45:ℝ) < n q) :
    (S.card:ℝ) ≤ 4^k * D * X ^ (0.19:ℝ) := by
  induction k generalizing S with
  | zero => simpa using h X le_rfl S n (by simpa using hw) hs
  | succ k ih =>
    let A := S.filter (fun p => (n p:ℝ) ≤ 2^k*(2*X))
    have ha := Finset.filter_subset (fun p => (n p:ℝ) ≤ 2^k*(2*X)) S
    have hA := ih A (fun p hp =>
      ⟨(hw p (ha hp)).1,(Finset.mem_filter.mp hp).2,(hw p (ha hp)).2.2⟩)
      (fun p a q b => hs p (ha a) q (ha b))
    let t := (2:ℝ)^k*2
    have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num)
    have ht' : t ≤ 2*4^k := by
      unfold t
      rw [mul_comm]
      gcongr
      norm_num
    have hB : ((S \ A).card:ℝ) ≤ D * (t*X)^(0.19:ℝ) := by
      refine h _ (by nlinarith) _ n ?_ (fun p a q b =>
        hs p (Finset.mem_sdiff.mp a).1 q (Finset.mem_sdiff.mp b).1)
      intro p hp
      obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hp
      have hgt : 2^k*(2*X) < (n p:ℝ) := lt_of_not_ge fun r => b (Finset.mem_filter.mpr ⟨a,r⟩)
      have hu := (hw p a).2.1
      rw [pow_succ] at hu
      unfold t
      exact ⟨by linarith,by linarith,(hw p a).2.2⟩
    have hB' : ((S \ A).card:ℝ) ≤ D * (2*4^k * X^(0.19:ℝ)) := by
      rw [Real.mul_rpow (by linarith : 0 ≤ t) hp.le] at hB
      exact hB.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((rpow_le_self_of_one_le ht (by norm_num)).trans ht') (by positivity)) hd.le)
    have eq : ((S \ A).card:ℝ) + A.card = S.card := by
      rw [← Nat.cast_add, Finset.card_sdiff_add_card_eq_card (show A ⊆ S from ha)]
    rw [pow_succ]
    linarith only [hA,hB',eq,show 0 ≤ (4:ℝ)^k*D*X^(0.19:ℝ) by positivity]

/-- Uniform exceptional-set bound on integers, including nonprime parents. -/
def BadParents (c B D : ℝ) : Prop :=
  ∀ᶠ Y : ℝ in atTop, ∀ S : Finset ℕ,
    (∀ p ∈ S, Y ≤ p ∧ (p:ℝ) ≤ 2*Y ∧ ¬ Good c B p) →
    (S.card:ℝ) ≤ D*Y^(c*0.19)

theorem badParents {c : ℝ} (hc : 20/11 ≤ c) (ht : c ≤ 3) (h : ExceptionalIntervals) :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ BadParents c B D := by
  obtain ⟨B,D,hb,hd,h⟩ := h
  obtain ⟨X,hX⟩ := eventually_atTop.1 h
  refine ⟨B,4^3*D,hb,by positivity,?_⟩
  have cp : 0 < c := by linarith
  filter_upwards [eventually_ge_atTop X,eventually_ge_atTop (10000:ℝ)] with Y hy hy' S hs
  have yp : 0 < Y := by linarith
  have hyc : X ≤ Y^c := hy.trans (self_le_rpow_of_one_le (by linarith) (by linarith))
  have aux (p : ℕ) (hp : p ∈ S) :=
    badWitness hc ht hb (hy'.trans (hs p hp).1) (hs p hp).2.2
  choose! n hn using aux
  rw [Real.rpow_mul yp.le]
  apply widen (Real.rpow_pos_of_pos yp c) hd (fun _ h => hX _ (hyc.trans h)) 3 S n
  · intro p hp
    obtain ⟨h₁,h₂,_,h₃⟩ := hn p hp
    refine ⟨(Real.rpow_le_rpow yp.le (hs p hp).1 cp.le).trans h₁,?_,h₃⟩
    have h := Real.rpow_le_rpow (Nat.cast_nonneg p) (hs p hp).2.1 cp.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) yp.le] at h
    have h2 : (2:ℝ)^c ≤ 8 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht).trans (by norm_num)
    linarith only [h₂,h,mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos yp c).le]
  · intro p hp q hq hpq
    have hpq' : (p:ℝ)+1 ≤ q := by exact_mod_cast hpq
    exact (hn p hp).2.2.1.trans_le
      ((Real.rpow_le_rpow (by positivity) hpq' cp.le).trans (hn q hq).1)

end MillsRigidity
