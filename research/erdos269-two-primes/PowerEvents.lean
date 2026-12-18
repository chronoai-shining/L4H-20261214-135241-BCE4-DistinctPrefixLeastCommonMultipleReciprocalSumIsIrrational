import PrefixHeight
import GreedyPrimeMerge

namespace TwoLetterCantor

def event (p q n : ℕ) : ℕ :=
  max (p ^ (positions p q n).1) (q ^ (positions p q n).2)

private theorem powers_ne {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hi : 0 < i) : p^i ≠ q^j := by
  intro he
  have h : p ∣ q^j := he ▸ dvd_pow_self _ hi.ne'
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))

theorem event_room {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (n : ℕ) :
    event p q n < p^((positions p q n).1+1) ∧
      event p q n < q^((positions p q n).2+1) := by
  induction n with
  | zero => simpa [event, positions] using And.intro hp.one_lt hq.one_lt
  | succ n ih =>
    have hpStep : p^((positions p q n).1+1) < p^((positions p q n).1+1+1) :=
      pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self _)
    have hqStep : q^((positions p q n).2+1) < q^((positions p q n).2+1+1) :=
      pow_lt_pow_right₀ hq.one_lt (Nat.lt_succ_self _)
    unfold event
    simp only [positions, advance]
    split
    · rename_i h
      simp only
      rw [max_eq_left ((le_max_right _ _ : _ ≤ event p q n).trans ih.1.le)]
      exact ⟨hpStep, lt_of_le_of_ne h (powers_ne hp hq hpq (Nat.zero_lt_succ _))⟩
    · rename_i h
      simp only
      rw [max_eq_right ((le_max_left _ _ : _ ≤ event p q n).trans ih.2.le)]
      exact ⟨Nat.lt_of_not_ge h, hqStep⟩

theorem event_succ {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (n : ℕ) :
    event p q (n+1) =
      min (p^((positions p q n).1+1)) (q^((positions p q n).2+1)) := by
  have hgap := event_room hp hq hpq n
  unfold event
  simp only [positions, advance]
  split
  · rename_i h
    simp only
    rw [min_eq_left h, max_eq_left ((le_max_right _ _ : _ ≤ event p q n).trans hgap.1.le)]
  · rename_i h
    simp only
    rw [min_eq_right (Nat.lt_of_not_ge h).le,
      max_eq_right ((le_max_left _ _ : _ ≤ event p q n).trans hgap.2.le)]

theorem event_mono {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    StrictMono (event p q) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [event_succ hp hq hpq]
  exact lt_min (event_room hp hq hpq n).1 (event_room hp hq hpq n).2

theorem event_smooth {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (n : ℕ) :
    Smooth p q (event p q n) := by
  cases n with
  | zero => simpa [event, positions] using (smooth_pow_left (q := q) hp 0)
  | succ n =>
    rw [event_succ hp hq hpq]
    rcases le_total (p^((positions p q n).1+1)) (q^((positions p q n).2+1)) with h | h
    · rw [min_eq_left h]
      exact smooth_pow_left hp _
    · rw [min_eq_right h]
      exact smooth_pow_right hq _

end TwoLetterCantor

namespace TwoLetterCantor

@[simp] theorem event_zero (p q : ℕ) : event p q 0 = 1 := by
  simp [event, positions]

theorem exists_event_interval {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hx : 0 < x) : ∃ m : ℕ, event p q m ≤ x ∧ x < event p q (m+1) := by
  classical
  have hm := event_mono hp hq hpq
  have h : ∃ k : ℕ, x < event p q k := ⟨x+1, lt_of_lt_of_le (Nat.lt_succ_self _) hm.le_apply⟩
  have hspec := Nat.find_spec h
  have hpos : 0 < Nat.find h := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, event_zero] at hspec
    omega
  obtain ⟨m,he⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  refine ⟨m, Nat.le_of_not_gt (Nat.find_min h (by omega)), ?_⟩
  rwa [he] at hspec

noncomputable def eventIndex (p q m : ℕ) : ℕ := by
  classical
  exact Nat.count (Smooth p q) (event p q m)

theorem smoothNth_eventIndex {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (m : ℕ) :
    smoothNth p q (eventIndex p q m) = event p q m := by
  classical
  exact Nat.nth_count (event_smooth hp hq hpq m)

theorem eventIndex_mono {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    StrictMono (eventIndex p q) := by
  intro m n hmn
  apply (smoothNth_mono (q := q) hp).lt_iff_lt.mp
  simp only [smoothNth_eventIndex hp hq hpq]
  exact event_mono hp hq hpq hmn

@[simp] theorem eventIndex_zero (p q : ℕ) : eventIndex p q 0 = 0 := by
  classical
  simp [eventIndex, Nat.count_succ, Smooth]

def eventProduct (p q m : ℕ) : ℕ :=
  p^((positions p q m).1) * q^((positions p q m).2)

@[simp] theorem eventProduct_zero (p q : ℕ) : eventProduct p q 0 = 1 := by
  simp [eventProduct, positions]

theorem eventProduct_pos {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (m : ℕ) :
    0 < eventProduct p q m :=
  Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)

theorem eventProduct_succ (p q m : ℕ) :
    eventProduct p q (m+1) = eventProduct p q m * nextPrime p q m := by
  unfold eventProduct nextPrime
  simp only [positions, advance]
  split <;> simp only [pow_succ] <;> ring

theorem eventProduct_lt_succ {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (m : ℕ) :
    eventProduct p q m < eventProduct p q (m+1) := by
  have h : 1 < nextPrime p q m := by
    unfold nextPrime
    dsimp only
    split
    · exact hp.one_lt
    · exact hq.one_lt
  rw [eventProduct_succ]
  exact lt_mul_of_one_lt_right (eventProduct_pos hp hq m) h

theorem prefixLcm_event_interval {p q m n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hl : event p q m ≤ smoothNth p q n) (hu : smoothNth p q n < event p q (m+1)) :
    prefixLcm p q n = eventProduct p q m := by
  rw [event_succ hp hq hpq] at hu
  exact prefixLcm_height hp hq hpq ((le_max_left _ _).trans hl) ((le_max_right _ _).trans hl)
    (hu.trans_le (min_le_left _ _)) (hu.trans_le (min_le_right _ _))

theorem prefixLcm_at_event {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (m : ℕ) :
    prefixLcm p q (eventIndex p q m) = eventProduct p q m := by
  apply prefixLcm_event_interval hp hq hpq
  · rw [smoothNth_eventIndex hp hq hpq]
  · rw [smoothNth_eventIndex hp hq hpq]
    exact event_mono hp hq hpq (Nat.lt_succ_self _)

end TwoLetterCantor
