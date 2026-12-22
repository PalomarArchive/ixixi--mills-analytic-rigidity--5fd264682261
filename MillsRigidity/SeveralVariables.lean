module

public import MillsRigidity.Grid

@[expose] public section
noncomputable section
open Real Filter Topology Set Function

namespace MillsRigidity

variable {ι : Type*} [Fintype ι] {c : ι → ℝ} {d : ℝ} {F : (ι → ℝ) → ℝ}

theorem logProduct (hc : ∀ i, 1 < c i) (hd : 1 < d) (T : ∀ i, PrimeTree (c i))
    (hF : AnalyticOnNhd ℝ F (Box 0))
    (hm : ∀ x ∈ Grid (fun i => L (c i)), F x ∈ W d) :
    (∃ b ∈ W d, ∀ x ∈ Box 0, F x = b) ∨
    ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ 1 ≤ s+k ∧ d = c i ^ s ∧
      ∀ x ∈ Box 0, F x = exp (c i ^ k * x i) := by
  classical
  let E := fun i => (T i).paths
  have hsub (i) : E i ⊆ L (c i) := (T i).in_L
  have hp (i) : E i ⊆ Ioi 0 := fun _ hx => (hsub i hx).1
  have pos {x} (hx : x ∈ Grid E) : x ∈ Box 0 := fun i => hp i (hx i)
  have acc (i) (u) (hu : u ∈ E i) := accumulation (hc i) ((T i).branches (hc i)) hu
  have exist (i) : (E i).Nonempty := ((T i).branches (hc i)).1
  choose a ha using exist
  have ha' : a ∈ Grid E := ha
  by_cases hconst : ∀ z ∈ Grid E, ∀ i, ∃ b, ∀ t : ℝ, 0 < t → F (update z i t) = b
  · have he : EqOn F (fun _ => F a) (Box 0) :=
      grid_identity hF analyticOnNhd_const hp acc ha'
        (Eventually.of_forall fun _ hx => grid_constant hconst hp ha' hx)
    exact .inl ⟨F a,hm a (fun i => hsub i (ha i)),fun _ hx => he hx⟩
  right
  obtain ⟨z,hz,i,hn⟩ : ∃ z ∈ Grid E, ∃ i, ¬ ∃ b, ∀ t : ℝ, 0 < t → F (update z i t) = b := by
    simpa only [not_forall,exists_prop] using hconst
  have applySlice (x : ι → ℝ) (hx : x ∈ Grid E)
      (hn : ¬ ∃ b, ∀ t : ℝ, 0 < t → F (update x i t) = b) :=
    onLog (hc i) hd (T i) (slices hF (pos hx) i)
      (fun t ht => hm _ (put (E := fun j => L (c j)) (fun j => hsub j (hx j)) i ht)) hn
  obtain ⟨s,k,hs,hk,hbase,he⟩ := applySlice z hz hn
  have cp := zero_lt_one.trans (hc i)
  have hp' : 0 < c i ^ k := zpow_pos cp _
  have hz1 : F z = exp (c i ^ k * z i) := by simpa using he _ (pos hz i)
  have hl := lock (hc i) (hF z (pos hz)).continuousAt
    (continuous_apply i).continuousAt (pos hz i) hz1
  have cont (t : ℝ) (ht : 0 < t) : ContinuousAt (fun y => F (update y i t)) z :=
    by
      have hu : ContinuousAt (fun y : ι → ℝ => update y i t) z :=
        continuousAt_id.update i (continuousAt_const (y := t))
      exact ContinuousAt.comp (f := fun y : ι → ℝ => update y i t) (g := F) (x := z)
        (hF _ (putBox (pos hz) i ht)).continuousAt hu
  have hne : F (update z i 1) - F (update z i 2) ≠ 0 := by
    rw [he _ zero_lt_one, he _ (by norm_num)]
    exact sub_ne_zero.mpr (exp_lt_exp.mpr (by linarith)).ne
  have hdif := ((cont 1 zero_lt_one).sub (cont 2 (by norm_num))).eventually_ne hne
  have hg : AnalyticOnNhd ℝ (fun x : ι → ℝ => exp (c i ^ k * x i)) (Box 0) := by
    intro x _
    exact analyticAt_rexp.comp (analyticAt_const.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt x))
  refine ⟨i,s,k,hs,hk,hbase,fun x hx => ?_⟩
  apply grid_identity hF hg hp acc hz _ hx
  filter_upwards [hl,hdif] with y hy hdiff
  intro hye
  have hn' : ¬ ∃ b, ∀ t : ℝ, 0 < t → F (update y i t) = b := by
    rintro ⟨b,hb⟩
    exact hdiff (sub_eq_zero.mpr ((hb 1 zero_lt_one).trans (hb 2 (by norm_num)).symm))
  obtain ⟨_,l,_,_,_,he'⟩ := applySlice y hye hn'
  have hyl : F y = exp (c i ^ l * y i) := by simpa using he' _ (pos hye i)
  rwa [hy l hyl] at hyl

/-- Product classification on the original positive domain. -/
theorem productClassification (hc : ∀ i, 1 < c i) (hd : 1 < d) (T : ∀ i, PrimeTree (c i))
    (hF : AnalyticOnNhd ℝ F (Box 1)) :
    MapsTo F (Grid (fun i => W (c i))) (W d) ↔
      (∃ b ∈ W d, ∀ x ∈ Box 1, F x = b) ∨
      ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ 1 ≤ s+k ∧ d = c i ^ s ∧
        ∀ x ∈ Box 1, F x = (x i) ^ (c i ^ k) := by
  constructor
  · intro hm
    let e := fun x : ι → ℝ => fun i => exp (x i)
    let l := fun x : ι → ℝ => fun i => log (x i)
    have he : AnalyticOnNhd ℝ (F ∘ e) (Box 0) := by
      intro x hx
      have ha : AnalyticAt ℝ e x := by
        apply AnalyticAt.pi (f := fun (i : ι) (x : ι → ℝ) => exp (x i))
        intro i
        exact analyticAt_rexp.comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt x)
      exact (hF (e x) (fun i => one_lt_exp_iff.mpr (hx i))).comp ha
    have hl {x : ι → ℝ} (hx : x ∈ Box 1) : l x ∈ Box 0 := fun i => log_pos (hx i)
    have hid {x : ι → ℝ} (hx : x ∈ Box 1) : (F ∘ e) (l x) = F x := by
      have h : e (l x) = x := funext fun i => exp_log (zero_lt_one.trans (hx i))
      rw [Function.comp_apply,h]
    rcases logProduct hc hd T he (fun x hx => hm (fun i => exp_mem_W.mpr (hx i))) with
      ⟨b,hb,h⟩ | ⟨i,s,k,hs,hk,hb,h⟩
    · exact .inl ⟨b,hb,fun x hx => (hid hx).symm.trans (h _ (hl hx))⟩
    · refine .inr ⟨i,s,k,hs,hk,hb,fun x hx => ?_⟩
      rw [rpow_def_of_pos (zero_lt_one.trans (hx i)),mul_comm]
      exact (hid hx).symm.trans (h _ (hl hx))
  · rintro (⟨b,hb,h⟩|⟨i,s,k,hs,hk,rfl,h⟩) x hx
    · rw [h x (fun i => (hx i).1)]; exact hb
    · rw [h x (fun j => (hx j).1)]; exact sufficient (hc i) hs hk (hx i)

end MillsRigidity
