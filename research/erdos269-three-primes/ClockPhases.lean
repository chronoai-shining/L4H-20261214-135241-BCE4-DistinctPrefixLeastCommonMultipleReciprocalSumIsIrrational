import SimultaneousReturn

open Finset

namespace PrimeMerge

theorem arbitrarily_late_clock_alignment {I : Type*} [Fintype I] (period : I → ℝ)
    (positive : ∀ i, 0 < period i) (bound : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, bound ≤ n ∧ ∃ exponent : I → ℤ, ∀ i, |(exponent i : ℝ) * period i - n| < ε := by
  classical
  let scale := 1 + ∑ i, period i
  have hscale : 0 < scale := by
    dsimp [scale]
    exact add_pos_of_pos_of_nonneg (by norm_num) (sum_nonneg (fun i _ => (positive i).le))
  obtain ⟨n,hn,hs⟩ := arbitrarily_large_simultaneous_return (fun i => (period i)⁻¹)
    bound (div_pos hε hscale)
  choose exponents close using hs
  refine ⟨n,hn,exponents,fun i => ?_⟩
  have hbound : period i ≤ scale := by
    have h := single_le_sum (f := period) (fun j _ => (positive j).le) (mem_univ i)
    dsimp [scale]
    linarith
  have mulClose := mul_lt_mul_of_pos_right (close i) (positive i)
  have scaled : (ε / scale) * period i ≤ ε := by
    calc
      (ε / scale) * period i ≤ (ε / scale) * scale :=
        mul_le_mul_of_nonneg_left hbound (div_nonneg hε.le hscale.le)
      _ = ε := div_mul_cancel₀ _ hscale.ne'
  have he : ((n : ℝ) * (period i)⁻¹ - (exponents i : ℝ)) * period i =
      (n : ℝ) - (exponents i : ℝ) * period i := by
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ (positive i).ne', mul_one]
  rw [← abs_sub_comm, ← he, abs_mul, abs_of_pos (positive i)]
  exact mulClose.trans_le scaled

theorem arbitrarily_late_reflected_clock_alignment {I : Type*} [Fintype I]
    (period : I → ℝ) (positive : ∀ i, 0 < period i) (center bound : ℕ)
    (old : I → ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, bound ≤ n ∧ ∃ exponent : I → ℤ, ∀ i,
      |((exponent i : ℝ) * period i - n) + ((old i : ℝ) * period i - center)| < ε := by
  obtain ⟨r,hr,k,hk⟩ := arbitrarily_late_clock_alignment period positive (bound+center) hε
  have hle : center ≤ r := by omega
  refine ⟨r-center,by omega,fun i => k i-old i,fun i => ?_⟩
  rw [Nat.cast_sub hle, Int.cast_sub]
  convert hk i using 2
  ring

end PrimeMerge

#print axioms PrimeMerge.arbitrarily_late_reflected_clock_alignment
