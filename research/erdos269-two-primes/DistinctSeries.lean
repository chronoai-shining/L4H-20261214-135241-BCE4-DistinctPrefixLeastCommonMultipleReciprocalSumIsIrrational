import PowerEvents

namespace TwoLetterCantor

private theorem first_occurrence_iff_event {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (n = 0 ∨ prefixLcm p q (n-1) < prefixLcm p q n) ↔ n ∈ Set.range (eventIndex p q) := by
  have hmono := smoothNth_mono (q := q) hp
  have hi := eventIndex_mono hp hq hpq
  obtain ⟨m, hl, hu⟩ := exists_event_interval hp hq hpq (smoothNth_mem (q := q) hp n).1
  have hnl : eventIndex p q m ≤ n := hmono.le_iff_le.mp (by
    rw [smoothNth_eventIndex hp hq hpq]
    exact hl)
  have hnlt : n < eventIndex p q (m+1) := hmono.lt_iff_lt.mp (by
    rw [smoothNth_eventIndex hp hq hpq]
    exact hu)
  have he := prefixLcm_event_interval hp hq hpq hl hu
  constructor
  · rintro (rfl | hg)
    · exact ⟨0,eventIndex_zero p q⟩
    · by_contra hn
      have hne : eventIndex p q m ≠ n := fun eq => hn ⟨m,eq⟩
      have hpast : event p q m ≤ smoothNth p q (n-1) := by
        rw [← smoothNth_eventIndex hp hq hpq]
        exact hmono.monotone (by omega)
      have hfuture : smoothNth p q (n-1) < event p q (m+1) :=
        (hmono.monotone (by omega)).trans_lt hu
      rw [prefixLcm_event_interval hp hq hpq hpast hfuture, he] at hg
      exact (lt_irrefl _ hg)
  · rintro ⟨i,rfl⟩
    cases i with
    | zero => exact Or.inl (eventIndex_zero p q)
    | succ i =>
      right
      have hlt : eventIndex p q i < eventIndex p q (i+1) := hi (Nat.lt_succ_self i)
      have hge : event p q i ≤ smoothNth p q (eventIndex p q (i+1)-1) := by
        rw [← smoothNth_eventIndex hp hq hpq]
        exact hmono.monotone (by omega)
      have hnext : smoothNth p q (eventIndex p q (i+1)-1) < event p q (i+1) := by
        rw [← smoothNth_eventIndex hp hq hpq]
        exact hmono (by omega)
      rw [prefixLcm_event_interval hp hq hpq hge hnext, prefixLcm_at_event hp hq hpq]
      exact eventProduct_lt_succ hp hq i

private theorem event_cast_eq_segmentProd (p q m : ℕ) :
    (eventProduct p q m : ℝ) = segmentProd (nextPrime p q) 0 m := by
  induction m with
  | zero => simp [segmentProd]
  | succ m ih =>
    rw [eventProduct_succ, Nat.cast_mul, ih]
    simp only [segmentProd, Finset.prod_range_succ, Nat.zero_add]

noncomputable def distinctSeries (p q : ℕ) : ℝ := by
  classical
  exact ∑' n : ℕ, if n = 0 ∨ prefixLcm p q (n-1) < prefixLcm p q n then
    (1 : ℝ) / (prefixLcm p q n : ℝ) else 0

theorem distinctSeries_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    distinctSeries p q = 1 + geometricTail (nextPrime p q) 0 := by
  classical
  let f : ℕ → ℝ := fun n => 1 / (prefixLcm p q n : ℝ)
  let e := Equiv.ofInjective (eventIndex p q) (eventIndex_mono hp hq hpq.ne).injective
  calc
    distinctSeries p q = ∑' n : ℕ, (Set.range (eventIndex p q)).indicator f n := by
      unfold distinctSeries
      congr 1
      funext n
      by_cases hn : n ∈ Set.range (eventIndex p q)
      · rw [ite_eq_left ((first_occurrence_iff_event hp hq hpq.ne).mpr hn), Set.indicator_of_mem hn]
      · rw [ite_eq_right ((first_occurrence_iff_event hp hq hpq.ne).not.mpr hn), Set.indicator_of_notMem hn]
    _ = ∑' n : ℕ, f (eventIndex p q n) :=
      (tsum_subtype _ f).symm.trans (e.tsum_eq (fun n => f n)).symm
    _ = ∑' n : ℕ, (1 : ℝ) / segmentProd (nextPrime p q) 0 n := by
      congr 1
      funext n
      simp only [f, prefixLcm_at_event hp hq hpq.ne, event_cast_eq_segmentProd]
    _ = 1 + geometricTail (nextPrime p q) 0 := by
      have hbase (n : ℕ) : nextPrime p q n = p ∨ nextPrime p q n = q := by
        unfold nextPrime
        dsimp only
        split
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hsum := (geometric_tail_property hp.two_le hpq hbase 0).2
      let terms : ℕ → ℝ := fun n => (1 : ℝ) / segmentProd (nextPrime p q) 0 n
      have hsum' : Summable terms := (summable_nat_add_iff (f := terms) 1).mp hsum
      change ∑' n, terms n = 1 + ∑' n, terms (n+1)
      rw [hsum'.tsum_eq_zero_add]
      have hzero : terms 0 = 1 := by simp [terms, segmentProd]
      rw [hzero]

theorem distinctSeries_irrational_of_two_primes {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) : Irrational (distinctSeries p q) := by
  rw [distinctSeries_eq hp hq hpq]
  simpa using (irrational_greedy_prime_merge p q hp hq hpq).intCast_add 1

end TwoLetterCantor

#print axioms TwoLetterCantor.distinctSeries_irrational_of_two_primes
