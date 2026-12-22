module

public import MillsRigidity.Cubes
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
open Real Filter Topology Set

namespace MillsRigidity

/-- A test interval with many primes. The left endpoint is excluded as in π(b)−π(a). -/
def Rich (B : ℝ) (n : ℕ) : Prop :=
  ∃ S : Finset ℕ, (n:ℝ) ^ (0.45:ℝ) ≤ B * log n * S.card ∧
    ∀ q ∈ S, Nat.Prime q ∧ n < q ∧ (q:ℝ) ≤ n + (n:ℝ) ^ (0.45:ℝ)

/-- A disjoint-interval consequence of Järviniemi, Theorem 3.2, θ = 0.45, ν = 0.01.
This proposition is an external input only, never an axiom. Indices need
not be consecutive. Using log n in Rich weakens the required lower bound. -/
def ExceptionalIntervals : Prop :=
  ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ᶠ X : ℝ in atTop, ∀ (S : Finset ℕ) (n : ℕ → ℕ),
    (∀ p ∈ S, X ≤ n p ∧ (n p:ℝ) ≤ 2*X ∧ ¬ Rich B (n p)) →
    (∀ p ∈ S, ∀ q ∈ S, p < q → (n p:ℝ) + (n p:ℝ) ^ (0.45:ℝ) < n q) →
    (S.card:ℝ) ≤ D * X ^ (0.19:ℝ)

def Good (c B : ℝ) (p : ℕ) : Prop :=
  ∃ S : Finset ℕ, (p:ℝ) ^ (c-1) ≤ (8*B) * log p * S.card ∧
    ∀ q ∈ S, Nat.Prime q ∧ (p:ℝ)^c ≤ q ∧ (q:ℝ) ≤ 2*(p:ℝ)^c ∧
      (q:ℝ)+1 < (p+1:ℝ)^c

private theorem packUnion {m : ℕ} {P L A : ℝ} (hl : 0 < L)
    (h : ∀ i : ℕ, i < m → ∃ S : Finset ℕ, L ≤ A*S.card ∧
      ∀ q ∈ S, Nat.Prime q ∧ P + i*(5/3*L) < (q:ℝ) ∧ (q:ℝ) ≤ P+(i+1:ℝ)*(5/3*L)) :
    ∃ S : Finset ℕ, m*L ≤ A*S.card ∧
      ∀ q ∈ S, Nat.Prime q ∧ P < (q:ℝ) ∧ (q:ℝ) ≤ P+m*(5/3*L) := by
  induction m with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ i ih =>
    obtain ⟨S,hs,hS⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨T,ht,hT⟩ := h i (by omega)
    have hd : Disjoint S T := Finset.disjoint_left.mpr fun q a b =>
      (hT q b).2.1.not_ge (hS q a).2.2
    refine ⟨S ∪ T,?_,?_⟩
    · rw [Finset.card_union_of_disjoint hd]; push_cast; linarith only [hs,ht]
    intro q hq
    push_cast
    rcases Finset.mem_union.mp hq with a|b
    · exact ⟨(hS q a).1,(hS q a).2.1,by linarith [(hS q a).2.2]⟩
    · have hi : 0 ≤ (i:ℝ)*L := by positivity
      exact ⟨(hT q b).1,by linarith [(hT q b).2.1],(hT q b).2.2⟩

private theorem room {p c : ℝ} (hp : 0 < p) (hc : 1 ≤ c) :
    p^c + c*p^(c-1) ≤ (p+1)^c := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ 1/p by linarith [one_div_pos.mpr hp]) hc
  have H := mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hp c).le
  rw [← mul_rpow hp.le (by positivity),show p*(1+1/p) = p+1 by field_simp] at H
  rw [Real.rpow_sub hp,Real.rpow_one]
  convert H using 1
  field_simp

/-- Each bad parent contains a poor interval with an integer starting point.
At c = 20/11 the packing uses a single interval. -/
theorem badWitness {c B : ℝ} (hc : 20/11 ≤ c) (ht : c ≤ 3) (hb : 0 < B)
    {p : ℕ} (hp : (10000:ℝ) ≤ p) (hbad : ¬ Good c B p) :
    ∃ n : ℕ, (p:ℝ)^c ≤ n ∧ (n:ℝ) ≤ 2*(p:ℝ)^c ∧
      (n:ℝ) + (n:ℝ) ^ (0.45:ℝ) < (p+1:ℝ)^c ∧ ¬ Rich B n := by
  let P := (p:ℝ)^c
  let H := (p:ℝ)^(c-1)
  let L := P^(0.45:ℝ)
  have hp1 : 1 < (p:ℝ) := by linarith
  have pp := zero_lt_one.trans hp1
  have hP : (p:ℝ) ≤ P := self_le_rpow_of_one_le hp1.le (by linarith)
  have hPp : 0 < P := pp.trans_le hP
  have hL : 0 < L := by unfold L; positivity
  have hLH : L ≤ H := by
    unfold L H P
    rw [← Real.rpow_mul pp.le]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
  have hLbig : 100 ≤ L := by
    have h1 : (10000:ℝ) ^ (1/2:ℝ) ≤ L := by
      unfold L P
      rw [← Real.rpow_mul pp.le]
      exact (Real.rpow_le_rpow (by norm_num) hp (by norm_num : (0:ℝ) ≤ 1/2)).trans
        (Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith))
    rw [←Real.sqrt_eq_rpow] at h1
    refine le_trans ?_ h1
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hHP : 5*H ≤ P := by
    have h : H * p = P := by
      unfold H P
      rw [← Real.rpow_add_one pp.ne', sub_add_cancel]
    linarith [mul_le_mul_of_nonneg_left hp (hL.le.trans hLH)]
  have hroom : P + 5/3*H + 1 < (p+1:ℝ)^c := by
    have hr : P + c * H ≤ (p+1:ℝ)^c := room pp (by linarith)
    linarith [mul_le_mul_of_nonneg_right hc (hL.le.trans hLH)]
  let m := ⌊H/L⌋₊
  have hm : (m:ℝ)*L ≤ H := (le_div_iff₀ hL).mp (Nat.floor_le (by positivity))
  have hm' : H ≤ 2*((m:ℝ)*L) := by
    have h1 : 1 ≤ m := Nat.le_floor (by simpa using (one_le_div hL).mpr hLH)
    have h2 : (1:ℝ) ≤ m := by exact_mod_cast h1
    have h3 : H < ((m:ℝ)+1)*L := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one _)
    linarith [mul_le_mul_of_nonneg_right h2 hL.le]
  by_contra hnone
  apply hbad
  have aux (i : ℕ) (hi : i < m) : ∃ S : Finset ℕ, L ≤ (4*B*log p)*S.card ∧
      ∀ q ∈ S, Nat.Prime q ∧ P + i*(5/3*L) < (q:ℝ) ∧ (q:ℝ) ≤ P+(i+1:ℝ)*(5/3*L) := by
    let a := P + i*(5/3*L)
    let n := ⌊a⌋₊ + 1
    have ha : P ≤ a := le_add_of_nonneg_right (by positivity)
    have hna : a < (n:ℝ) := by simpa [n] using Nat.lt_floor_add_one a
    have hnb : (n:ℝ) ≤ a+1 := by
      simpa [n] using add_le_add_left (Nat.floor_le (hPp.le.trans ha)) (1:ℝ)
    have hi' : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
    have hu : P+(i+1:ℝ)*(5/3*L) ≤ P + 5/3*H := by
      linarith only [mul_le_mul_of_nonneg_right hi' hL.le, hm]
    have hn : P ≤ n := ha.trans hna.le
    have hpos : 0 < (n:ℝ) := hPp.trans_le hn
    have hlim : (n:ℝ) ≤ 1.5*P := by unfold a at hnb; linarith
    have hl : (n:ℝ)^(0.45:ℝ) ≤ 1.5*L := calc
      _ ≤ (1.5*P)^(0.45:ℝ) := Real.rpow_le_rpow hpos.le hlim (by norm_num)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1.5) hPp.le]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) hL.le
    have hend : (n:ℝ) + (n:ℝ)^(0.45:ℝ) ≤ P+(i+1:ℝ)*(5/3*L) := by
      unfold a at hnb; linarith only [hnb,hl,hLbig]
    have rich : Rich B n := by
      by_contra hnot
      exact hnone ⟨n,hn,by linarith,by linarith,hnot⟩
    obtain ⟨S,hS,hs⟩ := rich
    have hlog : log n ≤ 4 * log p := by
      have h := log_le_log hpos (show (n:ℝ) ≤ (p:ℝ)*P by
        linarith [mul_le_mul_of_nonneg_right hp hPp.le])
      unfold P at h
      rw [Real.log_mul pp.ne' (by positivity),Real.log_rpow pp] at h
      linarith [mul_le_mul_of_nonneg_right ht (log_pos hp1).le]
    refine ⟨S,?_,fun q hq => ⟨(hs q hq).1,hna.trans (by exact_mod_cast (hs q hq).2.1),
      (hs q hq).2.2.trans hend⟩⟩
    have hlo : L ≤ (n:ℝ)^(0.45:ℝ) := Real.rpow_le_rpow hPp.le hn (by norm_num)
    linarith only [hlo,hS,mul_le_mul_of_nonneg_right hlog
      (show 0 ≤ B*S.card by positivity)]
  obtain ⟨S,hs,hS⟩ := packUnion hL aux
  refine ⟨S,?_,?_⟩
  · change H ≤ _
    linarith only [hm',hs]
  intro q hq
  obtain ⟨pr,hq₁,hq₂⟩ := hS q hq
  exact ⟨pr,hq₁.le,by change _ ≤ 2*P; linarith,by linarith⟩

end MillsRigidity
