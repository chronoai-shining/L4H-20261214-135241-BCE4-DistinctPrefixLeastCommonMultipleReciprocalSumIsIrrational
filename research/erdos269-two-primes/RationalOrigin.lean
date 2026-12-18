import TwoLetterCantor

namespace TwoLetterCantor

private def numerator (base : ℕ → ℕ) (denom : ℕ) (first : ℤ) : ℕ → ℤ
  | 0 => first
  | n+1 => (base n : ℤ) * numerator base denom first n - denom

theorem periodic_of_rational_initial {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    (tail : ℕ → ℝ) (base : ℕ → ℕ) (first : ℚ) (hfirst : tail 0 = first)
    (hbase : ∀ n, base n = p ∨ base n = q)
    (htail : ∀ n, 1/((q : ℝ)-1) ≤ tail n ∧ tail n ≤ 1/((p : ℝ)-1))
    (hrec : ∀ n, tail (n+1) = (base n : ℝ) * tail n - 1) :
    ∃ start period : ℕ, 0 < period ∧ ∀ n, start ≤ n → base (n+period) = base n := by
  let d := first.den
  let z := numerator base d first.num
  have hd : 0 < d := first.den_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hz (n : ℕ) : tail n = (z n : ℝ)/d := by
    induction n with
    | zero =>
      rw [hfirst]
      change (first : ℝ) = (first.num : ℝ)/first.den
      exact_mod_cast (Rat.num_div_den first).symm
    | succ n ih =>
      rw [hrec, ih]
      change (base n : ℝ) * ((z n : ℝ)/d) - 1 =
        (((base n : ℤ) * z n - d : ℤ) : ℝ)/d
      push_cast
      field_simp
  have hpos (n : ℕ) : 0 ≤ z n := by
    have hq1 : 0 < (q : ℝ)-1 := by
      have hq : 2 ≤ (q : ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
      linarith
    have h := (htail n).1
    rw [hz] at h
    have hR : 0 ≤ (z n : ℝ) / d := le_trans (by positivity) h
    have hZ : 0 ≤ (z n : ℝ) := by simpa using (le_div_iff₀ hdR).mp hR
    exact_mod_cast hZ
  have hzD (n : ℕ) : z n ≤ d := by
    have hpR : 2 ≤ (p : ℝ) := by exact_mod_cast hp
    have hpR1 : 0 < (p : ℝ)-1 := by linarith
    have h := (htail n).2
    rw [hz] at h
    have h1 : (1 : ℝ)/((p : ℝ)-1) ≤ 1 := by
      apply (div_le_iff₀ hpR1).mpr
      linarith
    have h2 := (div_le_iff₀ hdR).mp (h.trans h1)
    have h3 : (z n : ℝ) ≤ d := by linarith
    exact_mod_cast h3
  let tailQ (n : ℕ) : ℚ := (z n : ℚ) / d
  have cast_tail (n : ℕ) : (tailQ n : ℝ) = tail n := by
    rw [hz]
    simp [tailQ]
  have num_bound (n : ℕ) : (z n).toNat ≤ d := by
    exact (Int.toNat_le).2 (hzD n)
  have tail_bound (n : ℕ) : 1/((q : ℚ)-1) ≤ tailQ n ∧ tailQ n ≤ 1/((p : ℚ)-1) := by
    have hc := cast_tail n
    constructor
    · have hR : 1 / ((q : ℝ)-1) ≤ (tailQ n : ℝ) := by simpa only [hc] using (htail n).1
      exact_mod_cast hR
    · have hR : (tailQ n : ℝ) ≤ 1 / ((p : ℝ)-1) := by simpa only [hc] using (htail n).2
      exact_mod_cast hR
  have tail_step (n : ℕ) : tailQ n = (1+tailQ (n+1))/(base n : ℚ) := by
    have base_pos : 0 < base n := by rcases hbase n with h|h <;> omega
    have hR : tail n = (1+tail (n+1))/(base n : ℝ) := by
      apply (eq_div_iff (by exact_mod_cast base_pos.ne')).mpr
      linarith only [hrec n]
    exact_mod_cast (show (tailQ n : ℝ) = (1+(tailQ (n+1) : ℝ))/(base n : ℝ) from by
      simpa only [cast_tail] using hR)
  have basic := rational_tail_periodic (p := (p : ℚ)) (q := (q : ℚ))
    (by exact_mod_cast hp) (by exact_mod_cast (show p+1 ≤ q by omega))
    tailQ (fun n => (base n : ℚ)) d (fun n => (z n).toNat)
    (fun n => by
      unfold tailQ
      have hZ : ((z n).toNat : ℤ) = z n := Int.toNat_of_nonneg (hpos n)
      have hQ : ((z n).toNat : ℚ) = (z n : ℚ) := by exact_mod_cast hZ
      rw [hQ])
    num_bound
    (fun n => by rcases hbase n with h|h <;> simp [h])
    tail_bound tail_step
  obtain ⟨start, period, hperiod, he⟩ := basic
  exact ⟨start, period, hperiod, fun n hn => by exact_mod_cast he n hn⟩

end TwoLetterCantor

#print axioms TwoLetterCantor.periodic_of_rational_initial
