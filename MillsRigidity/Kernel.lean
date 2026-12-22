module

public import Sidon.NumberTheory.SmoothedPrimeDetection

@[expose] public section
noncomputable section
open Sidon

namespace MillsRigidity

/-- Restrict the count to primes in the actual support of the kernel. -/
theorem detector_upper {x h t : ℝ} (hx : 1 < x) (hh : 0 < h)
    (hw : t + 128*h = Real.log x) :
    ∃ S : Finset ℕ,
      (∀ q ∈ S, Nat.Prime q ∧ t ≤ Real.log q ∧ Real.log q ≤ Real.log x) ∧
      (fwdDiff h)^[128] (smoothedMangoldt 126) t ≤
        h^127 * nonprimeMangoldtMass ⌊x⌋₊ + h^127 * (Real.log x * S.card) := by
  classical
  let A := Finset.Icc 1 ⌊x⌋₊
  let P (n : ℕ) := n.Prime ∧ t ≤ Real.log n ∧ Real.log n ≤ Real.log x
  let S := A.filter P
  refine ⟨S,fun q hq => (Finset.mem_filter.mp hq).2,?_⟩
  have he := fwdDiff_iter_smoothedMangoldt 126 hh.le t
  simp only [show 126 + 2 = 128 from rfl,Nat.cast_ofNat,hw,
    Real.exp_log (zero_lt_one.trans hx)] at he
  rw [he]
  let b (n : ℕ) := if n.Prime then 0 else ArithmeticFunction.vonMangoldt n
  have hb : nonprimeMangoldtMass ⌊x⌋₊ = ∑ n ∈ A, b n := rfl
  have hc : Real.log x * S.card = ∑ n ∈ A, if P n then Real.log x else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,mul_comm]
  rw [hb,hc, Finset.mul_sum, Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  have hk : primeDetectorKernel 128 h (t-Real.log n) ≤ h^127 :=
    (primeDetectorKernel_bounds (by decide : 0 < 128) hh.le _).2
  by_cases hp : Nat.Prime n
  · simp only [b,ite_eq_left hp,mul_zero,zero_add]
    by_cases hs : P n
    · rw [ite_eq_left hs, ArithmeticFunction.vonMangoldt_apply_prime hp,mul_comm]
      exact mul_le_mul hk hs.2.2 (Real.log_nonneg (by exact_mod_cast hp.one_le)) (by positivity)
    · rw [ite_eq_right hs, mul_zero,primeDetectorKernel_eq_zero (by decide) hh.le, mul_zero]
      simp only [P, hp, true_and, not_and_or, not_le] at hs
      push_cast
      rcases hs with hs|hs
      · right; linarith
      · left; linarith
  · simp only [b, ite_eq_right hp, P, hp, false_and, ↓reduceIte, mul_zero, add_zero]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hk ArithmeticFunction.vonMangoldt_nonneg

end MillsRigidity
