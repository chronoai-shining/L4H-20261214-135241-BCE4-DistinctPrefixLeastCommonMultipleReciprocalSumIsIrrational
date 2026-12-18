import TwoPrimeIrrational

open Finset

namespace TwoLetterCantor

def segmentProd (base : ℕ → ℕ) (n k : ℕ) : ℝ :=
  ∏ j ∈ range k, (base (n+j) : ℝ)

noncomputable def geometricTail (base : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, 1 / segmentProd base n (k+1)

private theorem segment_pos {base : ℕ → ℕ} (hb : ∀ j, 0 < base j) (n k : ℕ) :
    0 < segmentProd base n k := by
  apply prod_pos
  intro j _
  exact_mod_cast hb (n+j)

private theorem segment_bounds {base : ℕ → ℕ} {p q : ℕ} (hpq : p < q)
    (hb : ∀ n, base n = p ∨ base n = q) (n k : ℕ) :
    (p : ℝ)^k ≤ segmentProd base n k ∧ segmentProd base n k ≤ (q : ℝ)^k := by
  have point (j : ℕ) : (p : ℝ) ≤ (base j : ℝ) ∧ (base j : ℝ) ≤ q := by
    rcases hb j with h|h
    · simp only [h, le_rfl, true_and]
      exact_mod_cast hpq.le
    · simp only [h, le_rfl, and_true]
      exact_mod_cast hpq.le
  constructor
  · unfold segmentProd
    rw [← show (∏ _ ∈ range k, (p : ℝ)) = (p : ℝ)^k by simp]
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro j _
    exact (point (n+j)).1
  · unfold segmentProd
    rw [← show (∏ _ ∈ range k, (q : ℝ)) = (q : ℝ)^k by simp]
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro j _
    exact (point (n+j)).2

private theorem summable_reciprocal_power {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ => 1/p^(k+1)) ∧ (∑' k : ℕ, 1/p^(k+1)) = 1/(p-1) := by
  have hp0 : 0 < p := by linarith
  have hpinv : 0 ≤ p⁻¹ := by positivity
  have hlt : p⁻¹ < 1 := (inv_lt_one₀ hp0).mpr hp
  have hs := summable_geometric_of_lt_one hpinv hlt
  have he (k : ℕ) : 1 / p^(k+1) = p⁻¹ * (p⁻¹)^k := by
    rw [one_div, ← inv_pow, pow_succ']
  simp_rw [he]
  refine ⟨hs.mul_left p⁻¹, ?_⟩
  rw [hs.tsum_mul_left, tsum_geometric_of_lt_one hpinv hlt]
  field_simp

theorem geometric_tail_property {base : ℕ → ℕ} {p q : ℕ}
    (hp : 2 ≤ p) (hpq : p < q) (hb : ∀ n, base n = p ∨ base n = q) (n : ℕ) :
    (1/((q : ℝ)-1) ≤ geometricTail base n ∧ geometricTail base n ≤ 1/((p : ℝ)-1)) ∧
      Summable (fun k : ℕ => 1 / segmentProd base n (k+1)) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hpos (j : ℕ) : 0 < base j := by rcases hb j with h | h <;> omega
  have upper (k : ℕ) : 1/segmentProd base n (k+1) ≤ 1/(p : ℝ)^(k+1) :=
    one_div_le_one_div_of_le (pow_pos (by linarith : 0 < (p : ℝ)) _) (segment_bounds hpq hb n _).1
  have lower (k : ℕ) : 1/(q : ℝ)^(k+1) ≤ 1/segmentProd base n (k+1) :=
    one_div_le_one_div_of_le (segment_pos hpos n _) (segment_bounds hpq hb n _).2
  obtain ⟨hsP,sumP⟩ := summable_reciprocal_power hpR
  obtain ⟨hsQ,sumQ⟩ := summable_reciprocal_power hqR
  have hs : Summable (fun k : ℕ => 1 / segmentProd base n (k+1)) :=
    Summable.of_nonneg_of_le (fun k => by positivity [segment_pos hpos n (k+1)]) upper hsP
  refine ⟨⟨?_,?_⟩,hs⟩
  · rw [← sumQ]
    exact hsQ.tsum_le_tsum lower hs
  · rw [← sumP]
    exact hs.tsum_le_tsum upper hsP

private theorem segment_succ (base : ℕ → ℕ) (n k : ℕ) :
    segmentProd base n (k+1) = (base n : ℝ) * segmentProd base (n+1) k := by
  unfold segmentProd
  rw [prod_range_succ', Nat.add_zero, mul_comm]
  apply congrArg ((base n : ℝ) * ·)
  apply prod_congr rfl
  intro j _
  rw [show n+(j+1)=n+1+j by omega]

private theorem geometric_tail_recurrence {base : ℕ → ℕ} {p q : ℕ}
    (hp : 2 ≤ p) (hpq : p < q) (hb : ∀ n, base n = p ∨ base n = q) (n : ℕ) :
    geometricTail base (n+1) = (base n : ℝ) * geometricTail base n - 1 := by
  have hs := (geometric_tail_property hp hpq hb n).2
  have hbase : 0 < base n := by rcases hb n with h | h <;> omega
  have hR : (0 : ℝ) < base n := by exact_mod_cast hbase
  have he : geometricTail base n = (1 + geometricTail base (n+1))/(base n : ℝ) := by
    have hsum := hs.sum_add_tsum_nat_add 1
    rw [sum_range_one] at hsum
    change 1 / segmentProd base n 1 +
      (∑' k : ℕ, 1 / segmentProd base n (k+1+1)) = geometricTail base n at hsum
    have he0 : segmentProd base n 1 = (base n : ℝ) := by
      simp [segmentProd]
    have htail := (geometric_tail_property hp hpq hb (n+1)).2
    have unit (k : ℕ) : 1 / segmentProd base n (k+1+1) =
        (base n : ℝ)⁻¹ * (1 / segmentProd base (n+1) (k+1)) := by
      rw [segment_succ, one_div, one_div, mul_inv]
    simp_rw [he0, unit] at hsum
    rw [htail.tsum_mul_left] at hsum
    change (1 / (base n : ℝ)) + (base n : ℝ)⁻¹ * geometricTail base (n+1) =
      geometricTail base n at hsum
    rw [← hsum]
    ring
  have he' := (eq_div_iff hR.ne').mp he
  linarith only [he']

theorem irrational_two_prime_reciprocal_products {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (base : ℕ → ℕ) (hb : ∀ n, base n = p ∨ base n = q)
    (hcountP : ∀ n, p^(prefixCount p base n) ≤ q^(prefixCount q base n+1))
    (hcountQ : ∀ n, q^(prefixCount q base n) ≤ p^(prefixCount p base n+1)) :
    Irrational (geometricTail base 0) := by
  apply irrational_of_two_prime_merge hp hq hpq (geometricTail base) base hb hcountP hcountQ
    (fun n => (geometric_tail_property hp.two_le hpq hb n).1)
    (geometric_tail_recurrence hp.two_le hpq hb)

end TwoLetterCantor

#print axioms TwoLetterCantor.irrational_two_prime_reciprocal_products
