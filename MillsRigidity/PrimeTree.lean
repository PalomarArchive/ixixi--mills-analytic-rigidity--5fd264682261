module

public import MillsRigidity.Scales
public import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
open Real Filter Topology Set

namespace MillsRigidity

/-- Edges in logarithmic coordinates. The strict right inequality protects the floor. -/
def Edge (c : ℝ) (p q : ℕ) : Prop :=
  c * log p ≤ log q ∧ log (q+1 : ℝ) < c * log (p+1 : ℝ)

/-- A level-independent pool suffices, since all exponents are equal to c.
One can take the union of the labels in a pruned tree. -/
structure PrimeTree (c : ℝ) where
  labels : Set ℕ
  root : labels.Nonempty
  prime : ∀ p ∈ labels, Nat.Prime p
  B : ℝ
  pos : 0 < B
  children : ∀ p ∈ labels, ∃ S : Finset ℕ, 2 ≤ S.card ∧
    exp (c*log p - log p) ≤ B*log p*S.card ∧
    ∀ q ∈ S, q ∈ labels ∧ Edge c p q

namespace PrimeTree
variable {c : ℝ} (T : PrimeTree c)

/-- Reachability ensures every earlier level is controlled too. -/
def nodes : ℕ → Set ℕ
  | 0 => T.labels
  | n+1 => {q ∈ T.labels | ∃ p ∈ nodes n, Edge c p q}

theorem label {n p : ℕ} (h : p ∈ T.nodes n) : p ∈ T.labels := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

def paths : Set ℝ := {u | ∀ n : ℕ, ⌊exp (c^n*u)⌋₊ ∈ T.nodes n}

theorem in_L : T.paths ⊆ L c := by
  intro u hu
  have H (n : ℕ) := T.prime _ (T.label (hu n))
  refine ⟨?_,fun n _ => H n⟩
  have h := H 0
  rw [pow_zero,one_mul] at h
  have hl : (2:ℝ) ≤ ⌊exp u⌋₊ := by exact_mod_cast h.two_le
  exact Real.one_lt_exp_iff.mp (lt_of_lt_of_le (by linarith) (Nat.floor_le (exp_pos _).le))

def lo (c : ℝ) (n p : ℕ) := log p / c^n
def hi (c : ℝ) (n p : ℕ) := log (p+1 : ℝ) / c^n

theorem nest (hc : 1 < c) {n p q : ℕ} (h : Edge c p q) :
    lo c n p ≤ lo c (n+1) q ∧ hi c (n+1) q < hi c n p := by
  have cp := zero_lt_one.trans hc
  unfold lo hi
  rw [pow_succ', div_le_div_iff₀ (by positivity) (by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h.1 (pow_pos cp n).le]
  · linarith only [mul_lt_mul_of_pos_right h.2 (pow_pos cp n)]

theorem interval_label (hc : 1 < c) {n p : ℕ} {u : ℝ} (hp : Nat.Prime p)
    (h : lo c n p ≤ u ∧ u < hi c n p) : ⌊exp (c^n*u)⌋₊ = p := by
  have cp := zero_lt_one.trans hc
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [Nat.floor_eq_iff (exp_pos _).le, ← Real.log_le_iff_le_exp pp,
    ← Real.lt_log_iff_exp_lt (by positivity), mul_comm]
  exact ⟨(div_le_iff₀ (pow_pos cp _)).mp h.1,(lt_div_iff₀ (pow_pos cp _)).mp h.2⟩

theorem ancestors (hc : 1 < c) {n p : ℕ} {u : ℝ} (hn : p ∈ T.nodes n)
    (h : lo c n p ≤ u ∧ u < hi c n p) :
    ∀ k ≤ n, ⌊exp (c^k*u)⌋₊ ∈ T.nodes k := by
  induction n generalizing p with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    rwa [interval_label hc (T.prime _ (T.label hn)) h]
  | succ n ih =>
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rwa [interval_label hc (T.prime _ (T.label hn)) h]
    obtain ⟨q,hq,he⟩ := hn.2
    have hnest := nest (n := n) hc he
    exact ih hq ⟨hnest.1.trans h.1,h.2.trans hnest.2⟩ k (by omega)

theorem realize (hc : 1 < c) {n p : ℕ} (hn : p ∈ T.nodes n) :
    ∃ u ∈ T.paths, ⌊exp (c^n*u)⌋₊ = p := by
  have ex (p : T.labels) : ∃ q : T.labels, Edge c p q := by
    obtain ⟨S,hS,_,hs⟩ := T.children p p.property
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨⟨q,(hs q hq).1⟩,(hs q hq).2⟩
  choose next he using ex
  let r : ℕ → T.labels := fun i => Nat.rec ⟨p,T.label hn⟩ (fun _ q => next q) i
  have edge (i : ℕ) : Edge c (r i).val (r (i+1)).val := he (r i)
  have hr (i : ℕ) : (r i).val ∈ T.nodes (n+i) := by
    induction i with
    | zero => exact hn
    | succ i ih => exact ⟨(r (i+1)).property, (r i).val, ih, edge i⟩
  let l (i : ℕ) := lo c (n+i) (r i).val
  let b (i : ℕ) := hi c (n+i) (r i).val
  have hl : Monotone l := monotone_nat_of_le_succ fun i => (nest (n := n+i) hc (edge i)).1
  have hb : StrictAnti b := strictAnti_nat_of_succ_lt fun i => (nest (n := n+i) hc (edge i)).2
  have hlb (i : ℕ) : l i ≤ b i := by
    have hp := (T.prime _ (r i).property).pos
    have cp := zero_lt_one.trans hc
    exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hp)
      (by linarith)) (pow_pos cp _).le
  obtain ⟨u,hlo,hhi⟩ := exists_between_of_forall_le (range_nonempty l) (range_nonempty b)
    (by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact (hl (le_max_left i j)).trans
        ((hlb _).trans (hb.antitone (le_max_right i j))))
  have hu (i : ℕ) : l i ≤ u ∧ u < b i := ⟨hlo (mem_range_self i),
    lt_of_le_of_lt (hhi (mem_range_self (i+1))) (hb (Nat.lt_succ_self i))⟩
  have h0 : lo c n p ≤ u ∧ u < hi c n p := hu 0
  refine ⟨u,?_,interval_label hc (T.prime _ (T.label hn)) h0⟩
  intro k
  rcases le_total k n with hkn|hkn
  · exact T.ancestors hc hn h0 k hkn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [interval_label hc (T.prime _ (r i).property) (show lo c (n+i) (r i).val ≤ u ∧
    u < hi c (n+i) (r i).val from hu i)]
  exact hr i

end PrimeTree
end MillsRigidity

namespace MillsRigidity.PrimeTree

theorem same_floor {p : ℕ} (hp : Nat.Prime p) {x y : ℝ}
    (hx : ⌊exp x⌋₊ = p) (hy : ⌊exp y⌋₊ = p) :
    |y-x| ≤ 2 / exp x ∧ log p ≤ x ∧ x ≤ log p + 1 := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have pp' := zero_lt_one.trans pp
  obtain ⟨hx₁,hx₂⟩ := (Nat.floor_eq_iff (exp_pos _).le).mp hx
  obtain ⟨hy₁,hy₂⟩ := (Nat.floor_eq_iff (exp_pos _).le).mp hy
  have bound (a b : ℝ) (ha : exp a < p+1) (hb : (p:ℝ) ≤ exp b) :
      a-b ≤ 1/(p:ℝ) := by
    apply le_trans (b := 1/exp b) _ (by gcongr)
    rw [le_div_iff₀ (exp_pos _)]
    linarith [exp_gap b a]
  have h := bound x (log p) hx₂ (exp_log pp').ge
  refine ⟨?_,(Real.log_le_iff_le_exp pp').mpr hx₁,by
    linarith [one_div_le_one_div_of_le zero_lt_one pp.le]⟩
  exact (abs_sub_le_iff.mpr ⟨bound y x hy₂ hx₁,bound x y hx₂ hy₁⟩).trans
    ((div_le_div_iff₀ pp' (exp_pos _)).mpr (by linarith))

theorem branches {c : ℝ} (T : PrimeTree c) (hc : 1 < c) : Branches c T.paths := by
  obtain ⟨p₀,h₀⟩ := T.root
  obtain ⟨x,hx,_⟩ := T.realize hc (n := 0) (p := p₀) h₀
  refine ⟨⟨x,hx⟩,T.in_L,fun u hu => ⟨exp c*T.B,mul_pos (exp_pos _) T.pos,?_⟩⟩
  apply Eventually.of_forall
  intro n
  let p := ⌊exp (c^n*u)⌋₊
  have hn : p ∈ T.nodes n := hu n
  have hp := T.prime p (T.label hn)
  obtain ⟨S,hS,hcard,hs⟩ := T.children p (T.label hn)
  have ex (q) (hq : q ∈ S) : ∃ y ∈ T.paths, ⌊exp (c*c^n*y)⌋₊ = q ∧
      ⌊exp (c^n*y)⌋₊ = p := by
    have hq' : q ∈ T.nodes (n+1) := ⟨(hs q hq).1,p,hn,(hs q hq).2⟩
    obtain ⟨y,hy,he⟩ := T.realize hc hq'
    refine ⟨y,hy,by rwa [← pow_succ'],?_⟩
    have hnest := nest (n := n) hc (hs q hq).2
    have cp := zero_lt_one.trans hc
    have qp : 0 < (q:ℝ) := by exact_mod_cast (T.prime q (hs q hq).1).pos
    rw [Nat.floor_eq_iff (exp_pos _).le, ← Real.log_le_iff_le_exp qp,
      ← Real.lt_log_iff_exp_lt (by positivity), mul_comm (c^(n+1))] at he
    exact interval_label hc hp ⟨hnest.1.trans ((div_le_iff₀ (pow_pos cp _)).mpr he.1),
      ((lt_div_iff₀ (pow_pos cp _)).mpr he.2).trans hnest.2⟩
  choose! y hy hq hp' using ex
  refine ⟨S,y,hS,?_,fun q h => ⟨T.prime _ (hs q h).1,hy q h,?_,hq q h⟩⟩
  · obtain ⟨_,hlo,hhi⟩ := same_floor hp (x := c^n*u) (y := c^n*u) rfl rfl
    have cp := zero_lt_one.trans hc
    have hb := T.pos
    calc
      exp (c*(c^n*u)-c^n*u) ≤ exp c * exp (c*log p-log p) := by
        rw [← exp_add, exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left hhi cp.le]
      _ ≤ exp c * (T.B*log p*S.card) := by gcongr
      _ = exp c*T.B*log p*S.card := by ring
      _ ≤ _ := by gcongr
  · rw [mul_sub]
    exact (same_floor hp rfl (hp' q h)).1

end MillsRigidity.PrimeTree
