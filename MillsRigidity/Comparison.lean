module

public import MillsRigidity.Scales
public import MillsRigidity.Local

@[expose] public section
noncomputable section
open Real Filter Topology Set

namespace MillsRigidity

theorem parents_grow {c u : ℝ} (hc : 1 < c) (hu : 0 < u) :
    Tendsto (fun n : ℕ => c^n*u) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hc).atTop_mul_const hu

theorem near_parent {c u : ℝ} (hc : 1 < c) (hu : 0 < u) {U : Set ℝ} (hU : U ∈ 𝓝 u) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, |c^n*(y-u)| ≤ 2 / exp (c^n*u) → y ∈ U := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hU
  have ht : Tendsto (fun n : ℕ => 2 / exp (c^n*u)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_exp_atTop.comp (parents_grow hc hu))
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  intro y hy
  apply he
  rw [Metric.mem_ball, Real.dist_eq]
  have hm : 1 ≤ c^n := one_le_pow₀ hc.le
  rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hm)] at hy
  exact lt_of_le_of_lt ((le_mul_of_one_le_left (abs_nonneg _) hm).trans hy) hn

theorem scaled_regular {c u v L K m D : ℝ}
    (hc : 1 < c) (hu : 0 < u) (hv : 0 < v) (hl : 1 ≤ L)
    (hk₁ : c*L*u/v ≤ K) (hk₂ : c*L*v/u ≤ K)
    (hm : 0 < m) (hd : 0 < D) (h₁ : m*u ≤ D*v) (h₂ : D*v ≤ c*(m*u))
    {g : ℝ → ℝ} {y z : ℝ} (h : |g y - g z| ≤ L*|y-z| ∧ |y-z| ≤ L*|g y-g z|) :
    |D*g y-D*g z| ≤ K*|m*(y-z)| ∧ |c*m*y-c*m*z| ≤ K*|D*g y-D*g z| := by
  have cp := zero_lt_one.trans hc
  have lp := zero_lt_one.trans_le hl
  have h₃ : D*L ≤ K*m := by
    apply le_of_mul_le_mul_right _ hv
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hv).mp hk₁) hm.le,
      mul_le_mul_of_nonneg_right h₂ lp.le]
  have h₄ : c*m*L ≤ K*D := by
    apply le_of_mul_le_mul_right _ hu
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hu).mp hk₂) hd.le,
      mul_le_mul_of_nonneg_right h₁ (mul_pos cp lp).le]
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_mul, abs_of_pos hd, abs_of_pos hm,
    abs_of_pos (mul_pos cp hm)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h.1 hd.le,
      mul_le_mul_of_nonneg_right h₃ (abs_nonneg (y-z))]
  · linarith only [mul_le_mul_of_nonneg_left h.2 (mul_pos cp hm).le,
      mul_le_mul_of_nonneg_right h₄ (abs_nonneg (g y-g z))]

theorem alignment (bound : DiameterBound) {c d u : ℝ} {E : Set ℝ} {g : ℝ → ℝ}
    (hc : 1 < c) (hd : 1 < d) (tree : Branches c E)
    (map : ∀ y ∈ E, g y ∈ L d) (hu : u ∈ E) (reg : Regular g u) :
    Aligned c d u (g u) := by
  obtain ⟨L,hL,U,hU,hreg⟩ := reg
  obtain ⟨B,hB,hbr⟩ := tree.2.2 u hu
  have up := (tree.2.1 hu).1
  have vp := (map u hu).1
  let K := max c (max (c*L*u/g u) (c*L*g u/u))
  have hk : c ≤ K := le_max_left _ _
  let C := 9 * (4 * exp 1 * exp 1 * K + 1)
  intro δ hδ
  obtain ⟨N,_,sieve⟩ := bound
  have ht := parents_grow hc up
  filter_upwards [hbr, near_parent hc up hU,
    ht.eventually (eventually_gt_atTop (B*C^2/δ^2)),
    (Real.tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop (2*K)),
    (Real.tendsto_exp_atTop.comp (ht.const_mul_atTop hδ)).eventually (eventually_ge_atTop N)]
    with n hn hnear hbig hlarge hN
  obtain ⟨S,y,_,lower,hs⟩ := hn
  intro j hj h₁ h₂
  have hm := pow_pos (zero_lt_one.trans hc) n
  have hD := pow_pos (zero_lt_one.trans hd) j
  have hp := mul_pos hm up
  have hdp := mul_pos hδ hp
  have huy (q) (hq : q ∈ S) := hnear (y q) (hs q hq).2.2.1
  have scale {y z : ℝ} := scaled_regular (y := y) (z := z) hc up vp hL
    (show c*L*u/g u ≤ K from (le_max_left _ _).trans (le_max_right _ _))
    (show c*L*g u/u ≤ K from (le_max_right _ _).trans (le_max_right _ _))
    hm hD (by linarith only [h₁,hdp]) (by linarith only [h₂,hdp]) (g := g)
  apply count_contradiction hp hδ hB (C := C) hbig lower
  apply admissible (hc.le.trans hk) hlarge hp hδ hN sieve h₁ h₂ S
    (fun q => c^n*(y q-u)) (fun q => d^j*g (y q)) (fun q => c*c^n*y q)
  · intro q hq
    exact ⟨(hs q hq).1,(hs q hq).2.2.2,(map _ (hs q hq).2.1).2 j hj⟩
  · exact fun q hq => (hs q hq).2.2.1
  · exact fun q hq => (scale (hreg _ (huy q hq) u (mem_of_mem_nhds hU))).1
  · intro q hq
    rw [← mul_assoc, ← mul_sub, mul_assoc c, abs_mul, abs_of_pos (zero_lt_one.trans hc)]
    exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  · intro q hq r hr
    exact (scale (hreg _ (huy q hq) _ (huy r hr))).2

end MillsRigidity
