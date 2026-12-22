module

public import MillsRigidity.Counting

@[expose] public section
noncomputable section
open Real Filter Topology Set Finset

namespace MillsRigidity

theorem exp_gap (x y : ℝ) : exp x * (y-x) ≤ exp y - exp x := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add, add_sub_cancel] at h
  linarith

theorem exp_upper {x y T h : ℝ} (hx : x ≤ T+1) (hy : |x-y| ≤ h) :
    exp x - exp y ≤ exp 1 * exp T * h := by
  calc
    _ ≤ exp x * |x-y| := by
      have h' := mul_le_mul_of_nonneg_left (le_abs_self (x-y)) (exp_pos x).le
      linarith [exp_gap x y]
    _ ≤ _ := by rw [← exp_add, add_comm (1:ℝ) T]; gcongr

theorem floor_close {x y T : ℝ} (hx : T-1 ≤ x) (hy : T-1 ≤ y)
    (hf : ⌊exp x⌋₊ = ⌊exp y⌋₊) : |x-y| ≤ exp 1 / exp T := by
  have aux (a b : ℝ) (hb : T-1 ≤ b) (he : ⌊exp a⌋₊ = ⌊exp b⌋₊) :
      a-b ≤ exp 1 / exp T := by
    have hlt := Nat.lt_floor_add_one (exp a)
    rw [he] at hlt
    have hg : exp b * (a-b) ≤ 1 := by
      linarith [exp_gap b a, Nat.floor_le (exp_pos b).le]
    calc
      _ ≤ 1 / exp b := (le_div_iff₀ (exp_pos _)).mpr (by rwa [mul_comm])
      _ ≤ 1 / exp (T-1) := by gcongr
      _ = _ := by rw [exp_sub]; field_simp
  exact abs_sub_le_iff.mpr ⟨aux x y hy hf, aux y x hx hf.symm⟩

/-- Each prime child has a representative in E. P is the logarithm of the
unrounded parent. The lower bound is linear in 1/P. -/
def Branches (c : ℝ) (E : Set ℝ) : Prop :=
  E.Nonempty ∧ E ⊆ L c ∧ ∀ u ∈ E, ∃ B : ℝ, 0 < B ∧
    ∀ᶠ n : ℕ in atTop, let P := c^n*u
      ∃ (S : Finset ℕ) (y : ℕ → ℝ), 2 ≤ S.card ∧
        exp (c*P-P) ≤ B*P*S.card ∧
        ∀ q ∈ S, Nat.Prime q ∧ y q ∈ E ∧
          |c^n*(y q-u)| ≤ 2 / exp P ∧ ⌊exp (c*c^n*y q)⌋₊ = q

/-- The raw observations have controlled oscillation in the parent and on every fibre. -/
theorem observations {P Q R K : ℝ} (hk : 1 ≤ K) (hlarge : 2*K ≤ exp P)
    (S : Finset ℕ) (x a b : ℕ → ℝ)
    (hx : ∀ q ∈ S, |x q| ≤ 2 / exp P)
    (ha : ∀ q ∈ S, |a q - Q| ≤ K * |x q|)
    (hb : ∀ q ∈ S, |b q - R| ≤ K * |x q|)
    (hi : ∀ q ∈ S, ∀ r ∈ S, |b q - b r| ≤ K * |a q - a r|) :
    let M := 4 * exp 1 * exp 1 * K
    (∀ q ∈ S, ∀ r ∈ S, exp (a q) - exp (a r) ≤ M * exp (Q-P)) ∧
    (∀ q ∈ S, ∀ r ∈ S, ⌊exp (a q)⌋₊ = ⌊exp (a r)⌋₊ →
      exp (b q) - exp (b r) ≤ M * exp (R-Q)) := by
  have kp : 0 < K := by linarith
  have e1 := Real.add_one_le_exp 1
  have bound (q) (hq : q ∈ S) : K * |x q| ≤ 2*K / exp P := by
    rw [mul_comm (2:ℝ) K, mul_div_assoc]; gcongr; exact hx q hq
  have small : 2*K / exp P ≤ 1 := (div_le_one (exp_pos _)).mpr hlarge
  have ac (q) (h : q ∈ S) := abs_le.mp ((ha q h).trans (bound q h))
  constructor
  · intro q hq r hr
    have dist : |a q - a r| ≤ 4*K / exp P := by
      rw [show 4*K / exp P = 2 * (2*K / exp P) by ring]
      exact abs_sub_le_iff.mpr ⟨by linarith [(ac q hq).2, (ac r hr).1],
        by linarith [(ac r hr).2, (ac q hq).1]⟩
    refine (exp_upper (T := Q) (by linarith [(ac q hq).2]) dist).trans ?_
    rw [exp_sub]
    calc
      _ = 4 * exp 1 * 1 * K * (exp Q / exp P) := by ring
      _ ≤ _ := by gcongr; linarith
  · intro q hq r hr he
    have hdiff := (hi q hq r hr).trans (mul_le_mul_of_nonneg_left
      (floor_close (T := Q) (by linarith [(ac q hq).1]) (by linarith [(ac r hr).1]) he) kp.le)
    refine (exp_upper (T := R) (by
      linarith [(abs_le.mp ((hb q hq).trans (bound q hq))).2]) hdiff).trans ?_
    rw [exp_sub]
    calc
      _ = 1 * exp 1 * exp 1 * K * (exp R / exp Q) := by ring
      _ ≤ _ := by gcongr; norm_num

end MillsRigidity

namespace MillsRigidity

/-- The two prime counts are independent of how the representatives were selected. -/
theorem admissible {P Q R K δ N : ℝ} (hk : 1 ≤ K) (hlarge : 2*K ≤ exp P)
    (hP : 0 < P) (hd : 0 < δ) (hN : N ≤ exp (δ*P))
    (sieve : ∀ H : ℝ, N ≤ H → ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      (∀ p ∈ S, ∀ q ∈ S, (p : ℝ) - q ≤ H) → S.card * log H ≤ 9 * H)
    (hl : δ*P ≤ Q-P) (hu : δ*P ≤ R-Q)
    (S : Finset ℕ) (x a b : ℕ → ℝ)
    (hp : ∀ q ∈ S, Nat.Prime q ∧ ⌊exp (b q)⌋₊ = q ∧ Nat.Prime ⌊exp (a q)⌋₊)
    (hx : ∀ q ∈ S, |x q| ≤ 2 / exp P)
    (ha : ∀ q ∈ S, |a q - Q| ≤ K * |x q|)
    (hb : ∀ q ∈ S, |b q - R| ≤ K * |x q|)
    (hi : ∀ q ∈ S, ∀ r ∈ S, |b q - b r| ≤ K * |a q - a r|) :
    S.card * (δ*P)^2 ≤ (9 * (4 * exp 1 * exp 1 * K + 1))^2 * exp (R-P) := by
  let M := 4 * exp 1 * exp 1 * K
  have hm : 1 ≤ M := by
    have h1 : 1 ≤ exp 1 := Real.one_le_exp_iff.mpr zero_le_one
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) h1) h1) hk
  let f := fun q => ⌊exp (a q)⌋₊
  obtain ⟨h₁,h₂⟩ := observations hk hlarge S x a b hx ha hb hi
  refine twoScale (Q := Q) hd hP S f ?_ ?_
  · have hex (l) (h : l ∈ S.image f) : ∃ q ∈ S, f q = l := Finset.mem_image.mp h
    choose! r hr he using hex
    refine floorCount sieve (mul_pos hd hP).le hN hm hl _ ?_
      (f := fun l => exp (a (r l))) ?_ ?_
    · intro l h
      rw [← he l h]; exact (hp _ (hr l h)).2.2
    · exact fun l h => ⟨(exp_pos _).le, he l h⟩
    · exact fun l h t ht => h₁ _ (hr l h) _ (hr t ht)
  · intro l _
    refine floorCount sieve (mul_pos hd hP).le hN hm hu _ ?_
      (f := fun q => exp (b q)) ?_ ?_
    · exact fun q h => (hp q (mem_filter.mp h).1).1
    · exact fun q h => ⟨(exp_pos _).le,(hp q (mem_filter.mp h).1).2.1⟩
    · intro q h r h'
      exact h₂ q (mem_filter.mp h).1 r (mem_filter.mp h').1
        ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)

theorem count_contradiction {P R δ B C S : ℝ} (hP : 0 < P) (hδ : 0 < δ)
    (hB : 0 < B) (hbig : B*C^2/δ^2 < P)
    (lower : exp (R-P) ≤ B*P*S) (upper : S*(δ*P)^2 ≤ C^2*exp (R-P)) : False := by
  have h := mul_le_mul_of_nonneg_right lower (sq_nonneg (δ*P))
  have h' := mul_le_mul_of_nonneg_left upper (mul_pos hB hP).le
  have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp hbig)
    (mul_pos hP (exp_pos (R-P)))
  linarith only [h,h',hh]

end MillsRigidity
