import Mathlib

namespace PrimeMerge

theorem scaled_tails_of_rational (word : ℕ → ℕ) (tail : ℕ → ℝ)
    (bounded : ∀ n, 0 ≤ tail n ∧ tail n ≤ 1)
    (step : ∀ n, tail (n+1) = (word n : ℝ) * tail n - 1)
    (r : ℚ) (initial : tail 0 = r) :
    ∃ d : ℤ, 0 < d ∧ ∃ z : ℕ → ℤ,
      (∀ n, 0 ≤ z n ∧ z n ≤ d) ∧ (∀ n, z (n+1) = (word n : ℤ) * z n - d) := by
  let d : ℤ := r.den
  let z : ℕ → ℤ := Nat.rec r.num (fun n z => (word n : ℤ) * z - d)
  have hD : 0 < d := by
    dsimp [d]
    exact_mod_cast r.den_pos
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hD
  have hstep (n : ℕ) : z (n+1) = (word n : ℤ) * z n - d := rfl
  have hz (n : ℕ) : tail n * (d : ℝ) = (Int.cast (z n) : ℝ) := by
    induction n with
    | zero =>
      rw [initial]
      have eq : (r : ℝ) = (r.num : ℝ)/r.den := by exact_mod_cast (Rat.num_div_den r).symm
      rw [eq]
      change (r.num : ℝ) / r.den * (r.den : ℝ) = (r.num : ℝ)
      exact div_mul_cancel₀ _ (by exact_mod_cast r.den_ne_zero)
    | succ n ih =>
      rw [step, hstep]
      push_cast
      linear_combination (word n : ℝ) * ih
  refine ⟨d,hD,z,?_,hstep⟩
  intro n
  obtain ⟨hl,hu⟩ := bounded n
  have hb : 0 ≤ (Int.cast (z n) : ℝ) ∧ (Int.cast (z n) : ℝ) ≤ (d : ℝ) := by
    rw [← hz]
    exact ⟨mul_nonneg hl hdR.le, mul_le_of_le_one_left hdR.le hu⟩
  exact_mod_cast hb

private theorem growth_after_word (word : ℕ → ℕ) (z : ℕ → ℤ) (d : ℤ)
    (base : ∀ n, 2 ≤ word n) (step : ∀ n, z (n+1) = (word n : ℤ) * z n - d)
    {i j : ℕ} (m : ℕ) (same : ∀ k < m, word (i+k) = word (j+k)) :
    (2 : ℤ)^m * |z i - z j| ≤ |z (i+m) - z (j+m)| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs (k : ℕ) (hk : k < m) := same k (Nat.lt_succ_of_lt hk)
    have hprev := ih hs
    have eq : z (i+m+1) - z (j+m+1) = (word (i+m) : ℤ) * (z (i+m) - z (j+m)) := by
      rw [step, step, ← same m (Nat.lt_succ_self m)]
      ring
    have hbpos : 0 ≤ (word (i+m) : ℤ) := Int.natCast_nonneg _
    rw [← Nat.add_assoc, ← Nat.add_assoc, eq, abs_mul,
      abs_of_nonneg hbpos, pow_succ]
    have hb : (2 : ℤ) ≤ word (i+m) := by exact_mod_cast base (i+m)
    calc
      (2 : ℤ)^m * 2 * |z i - z j| = 2 * ((2 : ℤ)^m * |z i - z j|) := by ring
      _ ≤ 2 * |z (i+m) - z (j+m)| := mul_le_mul_of_nonneg_left hprev (by positivity)
      _ ≤ (word (i+m) : ℤ) * |z (i+m) - z (j+m)| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)

theorem eq_after_long_match (word : ℕ → ℕ) (z : ℕ → ℤ) (d : ℤ)
    (base : ∀ n, 2 ≤ word n) (step : ∀ n, z (n+1) = (word n : ℤ) * z n - d)
    (bounded : ∀ n, 0 ≤ z n ∧ z n ≤ d)
    {i j m : ℕ} (length : d < (2 : ℤ)^m)
    (same : ∀ k < m, word (i+k) = word (j+k)) :
    z i = z j ∧ z (i+m) = z (j+m) := by
  have start : z i = z j := by
    by_contra h
    have hunit : 1 ≤ |z i - z j| := by
      have positive : 0 < |z i - z j| := abs_pos.mpr (sub_ne_zero.mpr h)
      omega
    have hlarge := growth_after_word word z d base step m same
    have hbound : |z (i+m) - z (j+m)| ≤ d := by
      rw [abs_le]
      obtain ⟨hu1,hu2⟩ := bounded (i+m)
      obtain ⟨hv1,hv2⟩ := bounded (j+m)
      omega
    have hpow : (2 : ℤ)^m ≤ (2 : ℤ)^m * |z i - z j| :=
      le_mul_of_one_le_right (by positivity) hunit
    exact (not_le_of_gt length) (hpow.trans (hlarge.trans hbound))
  refine ⟨start, ?_⟩
  have propagate (k : ℕ) (hk : k ≤ m) : z (i+k) = z (j+k) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc, step, step,
        same k (by omega), ih (by omega)]
  exact propagate m le_rfl

end PrimeMerge

namespace PrimeMerge

def ContainsSeparatedReversals (word : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ i j a b c : ℕ, a ≠ c ∧
    (∀ k < m, word (i+k) = word (j+k)) ∧
    (word (i+m) = a ∧ word (i+m+1) = b ∧ word (i+m+2) = c) ∧
    (word (j+m) = c ∧ word (j+m+1) = b ∧ word (j+m+2) = a) ∧
    (∀ k < m, word ((i+m+3)+k) = word ((j+m+3)+k))

private theorem expand_three_steps (word : ℕ → ℕ) (z : ℕ → ℤ) (d : ℤ)
    (step : ∀ n, z (n+1) = (word n : ℤ) * z n - d)
    {i a b c : ℕ} (ha : word i = a) (hb : word (i+1) = b) (hc : word (i+2) = c) :
    z (i+3) = (c : ℤ) * b * a * z i - ((c : ℤ)*b+c+1)*d := by
  change z ((i+2)+1) = _
  rw [step (i+2), hc]
  change (c : ℤ) * z ((i+1)+1) - d = _
  rw [step (i+1), hb, step i, ha]
  ring

theorem irrational_of_separated_reversals (word : ℕ → ℕ)
    (base : ∀ n, 2 ≤ word n) (reversals : ContainsSeparatedReversals word)
    (tail : ℕ → ℝ) (bounded : ∀ n, 0 ≤ tail n ∧ tail n ≤ 1)
    (step : ∀ n, tail (n+1) = (word n : ℝ) * tail n - 1) :
    Irrational (tail 0) := by
  rintro ⟨r,hr⟩
  obtain ⟨d,hd,z,hbound,hstep⟩ := scaled_tails_of_rational word tail bounded step r hr.symm
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt d (by decide : 1 < (2 : ℤ))
  obtain ⟨i,j,a,b,c,hac,hprev,hi,hj,hnext⟩ := reversals m
  have initial := (eq_after_long_match word z d base hstep hbound hm hprev).2
  have final := (eq_after_long_match word z d base hstep hbound hm hnext).1
  rw [expand_three_steps word z d hstep hi.1 hi.2.1 hi.2.2,
    expand_three_steps word z d hstep hj.1 hj.2.1 hj.2.2, initial] at final
  have equ : ((a : ℤ)-c)*((b : ℤ)+1)*d = 0 := by
    linear_combination final
  have ah : (a : ℤ) - c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hac)
  have bh : (b : ℤ) + 1 ≠ 0 := by positivity
  exact (mul_ne_zero (mul_ne_zero ah bh) hd.ne') equ

end PrimeMerge

#print axioms PrimeMerge.irrational_of_separated_reversals
