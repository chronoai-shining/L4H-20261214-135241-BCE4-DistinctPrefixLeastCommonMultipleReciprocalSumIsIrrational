import GeneralDenominators
import ScaledTails

open Finset

namespace PrimeMerge

def segmentProduct (word : ℕ → ℕ) (start length : ℕ) : ℝ :=
  ∏ k ∈ range length, (word (start+k) : ℝ)

noncomputable def geometricTail (word : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, 1 / segmentProduct word n (k+1)

private theorem segment_succ (word : ℕ → ℕ) (n k : ℕ) :
    segmentProduct word n (k+1) = (word n : ℝ) * segmentProduct word (n+1) k := by
  unfold segmentProduct
  rw [prod_range_succ', Nat.add_zero, mul_comm]
  apply congrArg ((word n : ℝ) * ·)
  apply prod_congr rfl
  intro j _
  rw [show n+(j+1)=n+1+j by omega]

private theorem geometric_comparison {word : ℕ → ℕ} (base : ∀ n, 2 ≤ word n) (n k : ℕ) :
    0 ≤ 1 / segmentProduct word n (k+1) ∧
      1 / segmentProduct word n (k+1) ≤ (1/2 : ℝ)^(k+1) := by
  have lower : (2 : ℝ)^(k+1) ≤ segmentProduct word n (k+1) := by
    unfold segmentProduct
    rw [← show (∏ _ ∈ range (k+1), (2 : ℝ)) = (2 : ℝ)^(k+1) by simp]
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro j _
    exact_mod_cast base (n+j)
  have hpos : 0 < (2 : ℝ)^(k+1) := by positivity
  refine ⟨by positivity [hpos.trans_le lower], ?_⟩
  rw [div_pow, one_pow]
  exact one_div_le_one_div_of_le hpos lower

theorem geometricTail_properties {word : ℕ → ℕ} (base : ∀ n, 2 ≤ word n) (n : ℕ) :
    (0 ≤ geometricTail word n ∧ geometricTail word n ≤ 1) ∧
      Summable (fun k : ℕ => 1 / segmentProduct word n (k+1)) := by
  have geom := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) < 1)
  have hs_geom : Summable (fun k : ℕ => (1/2 : ℝ)^(k+1)) := (summable_nat_add_iff 1).mpr geom
  have hsum_geom : (∑' k : ℕ, (1/2 : ℝ)^(k+1)) = 1 := by
    simp_rw [pow_succ']
    rw [geom.tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hs := Summable.of_nonneg_of_le (fun k => (geometric_comparison base n k).1)
    (fun k => (geometric_comparison base n k).2) hs_geom
  refine ⟨⟨tsum_nonneg (fun k => (geometric_comparison base n k).1), ?_⟩,hs⟩
  rw [← hsum_geom]
  exact hs.tsum_le_tsum (fun k => (geometric_comparison base n k).2) hs_geom

theorem geometricTail_step {word : ℕ → ℕ} (base : ∀ n, 2 ≤ word n) (n : ℕ) :
    geometricTail word (n+1) = (word n : ℝ) * geometricTail word n - 1 := by
  have hword : 0 < (word n : ℝ) := by exact_mod_cast (by have h := base n; omega : 0 < word n)
  have h0 := (geometricTail_properties base n).2.tsum_eq_zero_add
  have shift (k : ℕ) : 1 / segmentProduct word n (k+1+1) =
      (word n : ℝ)⁻¹ * (1 / segmentProduct word (n+1) (k+1)) := by
    rw [segment_succ, one_div, one_div, mul_inv]
  simp_rw [shift] at h0
  rw [(geometricTail_properties base (n+1)).2.tsum_mul_left, segment_succ] at h0
  simp only [segmentProduct, range_zero, prod_empty, mul_one] at h0
  change geometricTail word n =
    1/(word n : ℝ) + (word n : ℝ)⁻¹ * geometricTail word (n+1) at h0
  rw [h0, one_div, mul_add, ← mul_assoc, mul_inv_cancel₀ hword.ne', one_mul]
  ring

private theorem height_event_product {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p)
    (hP : P.Nonempty) (n : ℕ) :
    (heightProduct P (event P n) : ℝ) = segmentProduct (base primes hP) 0 n := by
  induction n with
  | zero => simp [event_zero primes hP, heightProduct, segmentProduct, Nat.log_one_right]
  | succ n ih =>
    rw [height_at_event_succ primes hP, Nat.cast_mul, ih]
    simp only [segmentProduct, prod_range_succ, Nat.zero_add]

noncomputable def distinctSeries (P : Finset ℕ) : ℝ :=
  ∑' n : ℕ, if n = 0 ∨ prefixLcm P (n-1) < prefixLcm P n then
    (1 : ℝ) / (prefixLcm P n : ℝ) else 0

theorem distinctSeries_eq {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) :
    distinctSeries P = 1 + geometricTail (base primes hP) 0 := by
  classical
  let f : ℕ → ℝ := fun n => 1 / (prefixLcm P n : ℝ)
  let e := Equiv.ofInjective (eventIndex P) (eventIndex_mono primes hP).injective
  calc
    distinctSeries P = ∑' n : ℕ, (Set.range (eventIndex P)).indicator f n := by
      unfold distinctSeries
      congr 1
      funext n
      by_cases hn : n ∈ Set.range (eventIndex P)
      · rw [ite_eq_left ((first_occurrence_iff_event primes hP n).mpr hn), Set.indicator_of_mem hn]
      · rw [ite_eq_right ((first_occurrence_iff_event primes hP n).not.mpr hn), Set.indicator_of_notMem hn]
    _ = ∑' n : ℕ, f (eventIndex P n) :=
      (_root_.tsum_subtype _ f).symm.trans (e.tsum_eq (fun n => f n)).symm
    _ = ∑' n : ℕ, (1 : ℝ) / segmentProduct (base primes hP) 0 n := by
      congr 1
      funext n
      simp only [f, at_event primes hP, height_event_product primes hP]
    _ = 1 + geometricTail (base primes hP) 0 := by
      have hbase (n : ℕ) : 2 ≤ base primes hP n := (primes _ (base_mem primes hP n)).two_le
      have hsum := (geometricTail_properties hbase 0).2
      let terms : ℕ → ℝ := fun n => (1 : ℝ) / segmentProduct (base primes hP) 0 n
      have hsum' : Summable terms := (summable_nat_add_iff (f := terms) 1).mp hsum
      change ∑' n, terms n = 1 + ∑' n, terms (n+1)
      rw [hsum'.tsum_eq_zero_add]
      have hzero : terms 0 = 1 := by simp [terms, segmentProduct]
      rw [hzero]

theorem distinctSeries_irrational_of_separated_reversals {P : Finset ℕ}
    (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty)
    (reversal : ContainsSeparatedReversals (base primes hP)) : Irrational (distinctSeries P) := by
  rw [distinctSeries_eq primes hP]
  have hbase (n : ℕ) : 2 ≤ base primes hP n := (primes _ (base_mem primes hP n)).two_le
  have h := irrational_of_separated_reversals _ hbase reversal _ (fun n => (geometricTail_properties hbase n).1)
    (geometricTail_step hbase)
  simpa using h.intCast_add 1

end PrimeMerge

#print axioms PrimeMerge.distinctSeries_irrational_of_separated_reversals
