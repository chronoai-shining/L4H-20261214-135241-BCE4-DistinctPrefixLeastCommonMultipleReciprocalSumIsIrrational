import Mathlib

namespace TwoLetterCantor

theorem disjoint_ranges {p q : ℚ} (hp : 2 ≤ p) (hpq : p + 1 ≤ q) :
    (1 + 1 / (p - 1)) / q < (1 + 1 / (q - 1)) / p := by
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hproduct : 0 < p*q-p-q := by
    have h := mul_nonneg (show 0 ≤ p-2 by linarith)
      (show 0 ≤ q-1 by linarith)
    nlinarith
  have h := mul_pos (show 0 < q-p by linarith) hproduct
  field_simp [hp1.ne',hq1.ne',hp0.ne',hq0.ne']
  nlinarith only [h]

theorem same_tail_determines_base {p q u v x y : ℚ}
    (hp : 2 ≤ p) (hpq : p+1 ≤ q)
    (hx : x = p ∨ x = q) (hy : y = p ∨ y = q)
    (hu : 1/(q-1) ≤ u ∧ u ≤ 1/(p-1))
    (hv : 1/(q-1) ≤ v ∧ v ≤ 1/(p-1))
    (he : (1+u)/x = (1+v)/y) :
    x = y ∧ u = v := by
  have small {r : ℚ} (hr : r ≤ 1/(p-1)) :
      (1+r)/q ≤ (1+1/(p-1))/q :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have large {r : ℚ} (hr : 1/(q-1) ≤ r) :
      (1+1/(q-1))/p ≤ (1+r)/p :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hgap := disjoint_ranges hp hpq
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst x <;> subst y
  · refine ⟨rfl, ?_⟩
    have he' := (div_left_inj' (show p ≠ 0 by linarith)).mp he
    linarith
  · exfalso
    have hh := (small hv.2).trans_lt (hgap.trans_le (large hu.1))
    exact (ne_of_gt hh) he
  · exfalso
    have hh := (small hu.2).trans_lt (hgap.trans_le (large hv.1))
    exact (ne_of_lt hh) he
  · refine ⟨rfl, ?_⟩
    have he' := (div_left_inj' (show q ≠ 0 by linarith)).mp he
    linarith

theorem rational_tail_periodic {p q : ℚ} (hp : 2 ≤ p) (hpq : p+1 ≤ q)
    (tail base : ℕ → ℚ) (denom : ℕ) (num : ℕ → ℕ)
    (hrat : ∀ n, tail n = (num n : ℚ) / denom)
    (hnum : ∀ n, num n ≤ denom)
    (hbase : ∀ n, base n = p ∨ base n = q)
    (htail : ∀ n, 1/(q-1) ≤ tail n ∧ tail n ≤ 1/(p-1))
    (hrec : ∀ n, tail n = (1+tail (n+1))/base n) :
    ∃ start period : ℕ, 0 < period ∧ ∀ n, start ≤ n → base (n+period) = base n := by
  let state (n : ℕ) : Fin (denom+1) := ⟨num n, Nat.lt_succ_of_le (hnum n)⟩
  have hi : ¬ Function.Injective state := by
    intro hf
    let : Finite ℕ := Finite.of_injective state hf
    exact not_finite ℕ
  obtain ⟨i,j,hij,hs⟩ : ∃ i j, i ≠ j ∧ state i = state j := by
    by_contra hn
    exact hi (by intro i j hm; by_contra he; exact hn ⟨i,j,he,hm⟩)
  have hstart : tail i = tail j := by
    rw [hrat, hrat]
    exact congrArg (fun t : Fin (denom+1) => (t.val : ℚ)/denom) hs
  have chain {i j : ℕ} (he : tail i = tail j) : ∀ k,
      tail (i+k) = tail (j+k) ∧ base (i+k) = base (j+k) := by
    intro k
    have step (i j : ℕ) (hr : tail i = tail j) :=
      same_tail_determines_base hp hpq (hbase i) (hbase j) (htail (i+1)) (htail (j+1)) (by
        rw [← hrec i, ← hrec j]
        exact hr)
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      exact ⟨he, (step i j he).1⟩
    | succ k ih =>
      have h := (step (i+k) (j+k) ih.1).2
      exact ⟨h, (step (i+k+1) (j+k+1) h).1⟩
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨i, j-i, by omega, ?_⟩
    intro n hn
    have he := (chain hstart (n-i)).2
    simpa only [show i+(n-i)=n by omega, show j+(n-i)=n+(j-i) by omega] using he.symm
  · refine ⟨j, i-j, by omega, ?_⟩
    intro n hn
    have he := (chain hstart.symm (n-j)).2
    simpa only [show j+(n-j)=n by omega, show i+(n-j)=n+(i-j) by omega] using he.symm

end TwoLetterCantor

#print axioms TwoLetterCantor.rational_tail_periodic
