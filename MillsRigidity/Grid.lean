module

public import MillsRigidity.Analytic
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
open Real Filter Topology Set Function

namespace MillsRigidity
variable {ι : Type*} [DecidableEq ι]

def Box (b : ℝ) : Set (ι → ℝ) := {x | ∀ i, b < x i}
def Grid (E : ι → Set ℝ) : Set (ι → ℝ) := {x | ∀ i, x i ∈ E i}

theorem put {E : ι → Set ℝ} {x : ι → ℝ} (hx : x ∈ Grid E)
    (i : ι) {t : ℝ} (ht : t ∈ E i) : update x i t ∈ Grid E := by
  intro j
  by_cases h : j = i
  · subst j; simpa
  · rw [update_of_ne h]; exact hx j

theorem putBox {x : ι → ℝ} {b : ℝ} (hx : x ∈ Box b)
    (i : ι) {t : ℝ} (ht : b < t) : update x i t ∈ Box b :=
  put (E := fun _ => Ioi b) hx i ht

variable [Fintype ι]

theorem slices {F : (ι → ℝ) → ℝ} (h : AnalyticOnNhd ℝ F (Box 0))
    {x : ι → ℝ} (hx : x ∈ Box 0) (i : ι) :
    AnalyticOnNhd ℝ (fun t => F (update x i t)) (Ioi 0) := by
  intro t ht
  have ha : AnalyticAt ℝ (fun r => update x i r) t := by
    apply AnalyticAt.pi (f := fun j r => update x i r j)
    intro j
    by_cases he : j = i
    · subst j; simp only [update_self]; exact analyticAt_id
    · simp only [update_of_ne he]; exact analyticAt_const
  exact (h _ (putBox hx i ht)).comp ha

theorem grid_identity {F G : (ι → ℝ) → ℝ} {E : ι → Set ℝ}
    (hF : AnalyticOnNhd ℝ F (Box 0)) (hG : AnalyticOnNhd ℝ G (Box 0))
    (hp : ∀ i, E i ⊆ Ioi 0)
    (hacc : ∀ i, ∀ t ∈ E i, ∃ᶠ y in 𝓝[≠] t, y ∈ E i)
    {a : ι → ℝ} (ha : a ∈ Grid E) (h : ∀ᶠ z in 𝓝 a, z ∈ Grid E → F z = G z) :
    EqOn F G (Box 0) := by
  have step (s : Finset ι) : ∀ᶠ z in 𝓝 a, z ∈ Grid E → ∀ x ∈ Box (ι := ι) 0,
      (∀ j ∉ s, x j = z j) → F x = G x := by
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [h] with z hz
      intro hze x _ he
      have : x = z := funext fun j => he j (by simp)
      exact this.symm ▸ hz hze
    | @insert i s _ ih =>
      filter_upwards [eventually_eventually_nhds.mpr ih] with z hz
      intro hze x hx he
      have ht : Tendsto (fun t => update z i t) (𝓝 (z i)) (𝓝 z) := by
        simpa using (tendsto_const_nhds (x := z)).update i (show Tendsto (fun t : ℝ => t) (𝓝 (z i)) (𝓝 (z i)) from tendsto_id)
      have hi : ∃ᶠ t in 𝓝[≠] (z i), F (update x i t) = G (update x i t) := by
        apply ((hacc i _ (hze i)).and_eventually ((ht.eventually hz).filter_mono
          nhdsWithin_le_nhds)).mono
        rintro t ⟨hte,htz⟩
        apply htz (put hze i hte) _ (putBox hx i (hp i hte))
        intro j hj
        by_cases hji : j = i
        · subst j; simp
        · rw [update_of_ne hji, update_of_ne hji]
          exact he j (by simp [hji,hj])
      have hg := (slices hF hx i).eqOn_of_preconnected_of_frequently_eq
        (slices hG hx i) isPreconnected_Ioi (hp i (hze i)) hi
      simpa using hg (show x i ∈ Ioi (0:ℝ) from hx i)
  exact fun x hx => (step Finset.univ).self_of_nhds ha x hx (by simp)

theorem grid_constant {F : (ι → ℝ) → ℝ} {E : ι → Set ℝ}
    (h : ∀ z ∈ Grid E, ∀ i, ∃ b, ∀ t : ℝ, 0 < t → F (update z i t) = b)
    (hp : ∀ i, E i ⊆ Ioi 0) {a x : ι → ℝ} (ha : a ∈ Grid E) (hx : x ∈ Grid E) :
    F x = F a := by
  have step (s : Finset ι) : ∀ z ∈ Grid E, (∀ i ∉ s, z i = a i) → F z = F a := by
    induction s using Finset.induction_on with
    | empty =>
      intro z _ he
      rw [show z = a from funext fun j => he j (by simp)]
    | @insert i s _ ih =>
      intro z hz he
      obtain ⟨b,hb⟩ := h z hz i
      have heq := hb (z i) (hp i (hz i))
      rw [update_eq_self] at heq
      rw [heq,← hb (a i) (hp i (ha i))]
      apply ih _ (put hz i (ha i))
      intro j hj
      by_cases hij : j = i
      · subst j; simp
      rw [update_of_ne hij]
      exact he j (by simp [hij,hj])
  exact step Finset.univ x hx (by simp)

end MillsRigidity
