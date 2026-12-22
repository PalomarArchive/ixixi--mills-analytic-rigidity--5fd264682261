module

public import MillsRigidity.Detector

public section
open Real Filter Set
namespace MillsRigidity

/-- Discarding finitely many input levels preserves the branching estimates. -/
theorem Branches.dilate {c : ℝ} {E : Set ℝ} (h : Branches c E) (hc : 1 < c) (a : ℕ) :
    Branches c ((fun u => c ^ a * u) '' E) := by
  refine ⟨h.1.image _, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact forward hc (h.2.1 hu) a
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨B, hB, he⟩ := h.2.2 u hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  refine ⟨B, hB, eventually_atTop.2 ⟨N, ?_⟩⟩
  intro n hn
  obtain ⟨S, y, hS, hcard, hy⟩ := hN (n+a) (by omega)
  refine ⟨S, fun q => c ^ a * y q, hS, ?_, ?_⟩
  · simpa only [pow_add, mul_assoc] using hcard
  intro q hq
  obtain ⟨hp, hm, hdist, heq⟩ := hy q hq
  refine ⟨hp, ⟨y q, hm, rfl⟩, ?_, ?_⟩
  · simpa only [← mul_sub, pow_add, mul_assoc] using hdist
  · simpa only [pow_add, mul_assoc] using heq

/-- On some test set even an arbitrarily long backward shift is allowed.
The same map fails the inclusion on the whole logarithmic input set. -/
theorem Branches.backward_example {c : ℝ} {E : Set ℝ} (h : Branches c E) (hc : 1 < c)
    (a : ℕ) :
    let k : ℤ := -((a : ℤ) + 1)
    let f := fun u : ℝ => exp (c ^ k * u)
    (∃ E' : Set ℝ, Branches c E' ∧ MapsTo f E' (W c)) ∧ ¬ MapsTo f (L c) (W c) := by
  have cp := zero_lt_one.trans hc
  constructor
  · refine ⟨_, h.dilate hc (a+1), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [exp_mem_W, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ cp.ne',
      Nat.cast_add, Nat.cast_one, neg_add_cancel, zpow_zero, one_mul]
    exact h.2.1 hu
  · intro hf
    have hind := firstLevel hc (h.1.mono h.2.1) (s := 1) (k := -((a : ℤ) + 1))
      (fun u hu => by rw [zpow_one]; exact exp_mem_W.mp (hf hu))
    omega

/-- Taking a c-th root adds exactly the omitted level-zero test. -/
theorem root_mem_iff {c x : ℝ} (hc : 1 < c) (hx : x ∈ W c) :
    x ^ (1 / c) ∈ W c ↔ Nat.Prime ⌊x⌋₊ := by
  have cp := zero_lt_one.trans hc
  have xp := zero_lt_one.trans hx.1
  rw [rpow_def_of_pos xp, exp_mem_W, mul_comm, one_div]
  constructor
  · intro h
    have h₁ := h.2 1 le_rfl
    rwa [pow_one, mul_inv_cancel_left₀ cp.ne', exp_log xp] at h₁
  · intro hp
    refine ⟨mul_pos (inv_pos.mpr cp) (log_pos hx.1), ?_⟩
    rintro (_ | n) hn
    · omega
    rw [pow_succ, mul_assoc, mul_inv_cancel_left₀ cp.ne']
    cases n with
    | zero => rwa [pow_zero, one_mul, exp_log xp]
    | succ n => exact (log_mem_L hx).2 (n+1) (by omega)

/-- The local cube-root inclusion holds on nonempty sections for every large prime. -/
theorem cubeRoot_local :
    ∀ᶠ p : ℕ in atTop, Nat.Prime p →
      let E := W 3 ∩ Ioo (p : ℝ) (p+1)
      E.Nonempty ∧ MapsTo (fun x : ℝ => x ^ (1 / (3 : ℝ))) E (W 3) := by
  let N := (eventually_atTop.1 (cubeChildren shortCount)).choose
  filter_upwards [eventually_ge_atTop N] with p hN
  intro hp
  constructor
  · have hl : p ∈ cubeTree.nodes 0 := ⟨hN, hp⟩
    obtain ⟨u, hu, hfloor⟩ := cubeTree.realize (by norm_num) hl
    rw [pow_zero, one_mul] at hfloor
    obtain ⟨hlo, hhi⟩ := (Nat.floor_eq_iff (exp_pos _).le).mp hfloor
    have hw := exp_mem_W.mpr (cubeTree.in_L hu)
    refine ⟨exp u, hw, lt_of_le_of_ne hlo ?_, hhi⟩
    intro he
    have hprime := hw.2 1 le_rfl
    rw [← he, pow_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← Nat.cast_pow, Nat.floor_natCast] at hprime
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 3) hprime
  · intro x hx
    apply (root_mem_iff (by norm_num : (1 : ℝ) < 3) hx.1).mpr
    have hfloor : ⌊x⌋₊ = p := (Nat.floor_eq_iff (zero_le_one.trans hx.1.1.le)).mpr
      ⟨hx.2.1.le, hx.2.2⟩
    rwa [hfloor]

end MillsRigidity
