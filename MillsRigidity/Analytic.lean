module

public import MillsRigidity.Comparison
public import MillsRigidity.PrimeTree
public import MillsRigidity.PrimeDiameter

@[expose] public section
noncomputable section
open Real Filter Topology Set

namespace MillsRigidity

variable {c d u : ℝ} {E : Set ℝ} {f : ℝ → ℝ}

theorem accumulation (hc : 1 < c) (tree : Branches c E) (hu : u ∈ E) :
    ∃ᶠ y in 𝓝[≠] u, y ∈ E := by
  rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
  intro U hU ho
  obtain ⟨_,_,h⟩ := tree.2.2 u hu
  obtain ⟨n,⟨S,y,hS,_,hs⟩,hnear⟩ :=
    (h.and (near_parent hc (tree.2.1 hu).1 (ho.mem_nhds hU))).exists
  by_contra hno
  have sub : S ⊆ {⌊exp (c*c^n*u)⌋₊} := by
    intro q hq
    obtain ⟨_,hy,hb,he⟩ := hs q hq
    have hye : y q = u := by
      by_contra hn
      exact hno ⟨y q,hnear _ hb,hy,hn⟩
    rw [hye] at he
    exact Finset.mem_singleton.mpr he.symm
  have hle := Finset.card_le_card sub
  rw [Finset.card_singleton] at hle
  omega

/-- An exponent determined at a point persists on nearby points whenever
it is known there to be an integer power of c. -/
theorem lock {α : Type*} [TopologicalSpace α] {x : α} {g v : α → ℝ}
    (hc : 1 < c) (hg : ContinuousAt g x) (hv : ContinuousAt v x)
    (hp : 0 < v x) {k : ℤ} (he : g x = exp (c^k*v x)) :
    ∀ᶠ y in 𝓝 x, ∀ l : ℤ, g y = exp (c^l*v y) → l = k := by
  have cp := zero_lt_one.trans hc
  have lc := log_pos hc
  let t (y : α) := log (log (g y)/v y) / log c
  have id (y : α) (hy : 0 < v y) (l : ℤ) (hl : g y = exp (c^l*v y)) : t y = l := by
    dsimp [t]
    rw [hl, log_exp, mul_div_cancel_right₀ _ hy.ne', log_zpow, mul_div_cancel_right₀ _ lc.ne']
  have tc : ContinuousAt t x := by
    have hg0 : g x ≠ 0 := by rw [he]; positivity
    have hr : log (g x) / v x ≠ 0 := by rw [he,log_exp]; positivity
    exact (((hg.log hg0).div hv hp.ne').log hr).div_const _
  have ht := tc.tendsto
  rw [id x hp k he] at ht
  filter_upwards [hv.eventually (lt_mem_nhds hp),
    ht.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with y hy hball
  intro l hl
  rw [id y hy l hl, Real.dist_eq] at hball
  by_contra hne
  have hd : 1 ≤ |(l:ℝ)-k| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  exact hball.not_ge hd

theorem pointwise (hc : 1 < c) (hd : 1 < d) (tree : Branches c E)
    (hf : AnalyticOnNhd ℝ f (Ioi 0)) (map : ∀ x ∈ E, f x ∈ W d)
    (hu : u ∈ E) (hne : deriv f u ≠ 0) :
    (∃ s : ℤ, 1 ≤ s ∧ d = c^s) ∧ ∃ k : ℤ, f u = exp (c^k*u) := by
  have hp := (tree.2.1 hu).1
  have h := alignment primeDiameter hc hd tree (g := fun x => log (f x))
    (fun y hy => log_mem_L (map y hy)) hu (regular_log (hf u hp) (map u hu).1 hne)
  obtain ⟨hs,k,hk⟩ := phase hc hd hp (log_pos (map u hu).1) h
  exact ⟨hs,k,by rw [← hk,exp_log (zero_lt_one.trans (map u hu).1)]⟩

/-- No lower bound on s+k is asserted for a test on the selected tree alone. -/
theorem onTree (hc : 1 < c) (hd : 1 < d) (tree : Branches c E)
    (hf : AnalyticOnNhd ℝ f (Ioi 0)) (map : ∀ x ∈ E, f x ∈ W d)
    (hn : ¬ ∃ a, ∀ x : ℝ, 0 < x → f x = a) :
    ∃ s k : ℤ, 1 ≤ s ∧ d = c^s ∧ ∀ x : ℝ, 0 < x → f x = exp (c^k*x) := by
  have ex : ∃ u ∈ E, deriv f u ≠ 0 := by
    by_contra! h
    obtain ⟨x,hx⟩ := tree.1
    have eq : EqOn (deriv f) (fun _ => 0) (Ioi 0) :=
      hf.deriv.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
        isPreconnected_Ioi (tree.2.1 hx).1 ((accumulation hc tree hx).mono h)
    exact hn (isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt) eq)
  obtain ⟨u,hu,hne⟩ := ex
  have hp := (tree.2.1 hu).1
  obtain ⟨⟨s,hs,hc'⟩,k,hk⟩ := pointwise hc hd tree hf map hu hne
  have hl := lock hc (hf u hp).continuousAt continuousAt_id hp hk
  have hnz := (hf.deriv u hp).continuousAt.eventually_ne hne
  have hg : AnalyticOnNhd ℝ (fun x : ℝ => exp (c^k*x)) (Ioi 0) := by
    intro x _
    exact analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)
  refine ⟨s,k,hs,hc',fun x hx => ?_⟩
  apply hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_Ioi
    (show u ∈ Ioi (0:ℝ) from hp) _ hx
  apply ((accumulation hc tree hu).and_eventually ((hl.and hnz).filter_mono nhdsWithin_le_nhds)).mono
  rintro y ⟨hy,hl',hd'⟩
  obtain ⟨l,h⟩ := (pointwise hc hd tree hf map hy hd').2
  rwa [hl' l h] at h

theorem onLog (hc : 1 < c) (hd : 1 < d) (T : PrimeTree c)
    (hf : AnalyticOnNhd ℝ f (Ioi 0)) (map : ∀ x ∈ L c, f x ∈ W d)
    (hn : ¬ ∃ a, ∀ x : ℝ, 0 < x → f x = a) :
    ∃ s k : ℤ, 1 ≤ s ∧ 1 ≤ s+k ∧ d = c^s ∧ ∀ x : ℝ, 0 < x → f x = exp (c^k*x) := by
  obtain ⟨s,k,hs,hc',he⟩ := onTree hc hd (T.branches hc) hf (fun _ hx => map _ (T.in_L hx)) hn
  refine ⟨s,k,hs,firstLevel hc ((T.branches hc).1.mono T.in_L) ?_,hc',he⟩
  intro y hy
  rw [← exp_mem_W, ← hc', ← he y hy.1]
  exact map y hy

/-- One-variable classification. PrimeTree is the sole external mathematical input. -/
theorem classification (hc : 1 < c) (hd : 1 < d) (T : PrimeTree c)
    (hf : AnalyticOnNhd ℝ f (Ioi 1)) :
    MapsTo f (W c) (W d) ↔
      (∃ a ∈ W d, ∀ x : ℝ, 1 < x → f x = a) ∨
      ∃ s k : ℤ, 1 ≤ s ∧ 1 ≤ s+k ∧ d = c^s ∧ ∀ x : ℝ, 1 < x → f x = x ^ (c^k) := by
  constructor
  · intro h
    have ha : AnalyticOnNhd ℝ (fun x => f (exp x)) (Ioi 0) :=
      fun x hx => (hf _ (one_lt_exp_iff.mpr hx)).comp analyticAt_rexp
    have hm : ∀ u ∈ L c, f (exp u) ∈ W d := fun _ hu => h (exp_mem_W.mpr hu)
    by_cases hn : ∃ a, ∀ x : ℝ, 0 < x → f (exp x) = a
    · obtain ⟨a,he⟩ := hn
      obtain ⟨u,hu⟩ := (T.branches hc).1.mono T.in_L
      exact .inl ⟨a,he u hu.1 ▸ hm u hu,fun x hx => by
        simpa only [exp_log (zero_lt_one.trans hx)] using he (log x) (log_pos hx)⟩
    obtain ⟨s,k,hs,hk,hd',he⟩ := onLog hc hd T ha hm hn
    refine .inr ⟨s,k,hs,hk,hd',fun x hx => ?_⟩
    rw [rpow_def_of_pos (zero_lt_one.trans hx),mul_comm]
    simpa only [exp_log (zero_lt_one.trans hx)] using he (log x) (log_pos hx)
  · rintro (⟨a,ha,he⟩|⟨s,k,hs,hk,rfl,he⟩) x hx
    · rw [he x hx.1]; exact ha
    · rw [he x hx.1]; exact sufficient hc hs hk hx

end MillsRigidity
