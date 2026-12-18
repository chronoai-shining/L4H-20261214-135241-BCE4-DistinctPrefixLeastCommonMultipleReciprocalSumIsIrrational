import ClockRanking
import ScaledTails

namespace PrimeMerge

structure IndexedWindow {I : Type*} (tag : I → ℕ) (word : ℕ → ℕ) where
  index : I → ℕ
  lower : ℕ
  upper : ℕ
  injective : Function.Injective index
  bounds : ∀ x, lower ≤ index x ∧ index x ≤ upper
  coverage : ∀ n, lower ≤ n → n ≤ upper → ∃ x, index x = n
  label : ∀ x, word (index x) = tag x

theorem IndexedWindow.rank {I : Type*} [Fintype I] {tag : I → ℕ} {word : ℕ → ℕ}
    (f : IndexedWindow tag word) (x : I) : rankIn f.index x = f.index x - f.lower :=
  rankIn_eq_sub f.index f.injective f.lower (fun y => (f.bounds y).1)
    (fun x k hl hu => f.coverage k hl (hu.le.trans (f.bounds x).2)) x

private theorem adjacent_of_no_between {I : Type*} {tag : I → ℕ} {word : ℕ → ℕ}
    (f : IndexedWindow tag word) {x y : I} (lt : f.index x < f.index y)
    (no : ∀ z, f.index x < f.index z → f.index z < f.index y → False) :
    f.index y = f.index x+1 := by
  by_contra! bad
  have hgap : f.index x+1 < f.index y := by omega
  obtain ⟨z,hz⟩ := f.coverage (f.index x+1) (by have h := (f.bounds x).1; omega)
    (hgap.le.trans (f.bounds y).2)
  exact no z (by omega) (by omega)

theorem words_from_reversed_centers {I : Type*} [Fintype I] {tag : I → ℕ} {word : ℕ → ℕ}
    (f g : IndexedWindow tag word) {a b c : I} (m : ℕ)
    (hf1 : f.index a < f.index b) (hf2 : f.index b < f.index c)
    (hg1 : g.index c < g.index b) (hg2 : g.index b < g.index a)
    (outside : ∀ x, x ≠ a → x ≠ b → x ≠ c →
      (f.index x < f.index a ∧ g.index x < g.index c) ∨
        (f.index c < f.index x ∧ g.index a < g.index x))
    (stable : ∀ x, x ≠ a → x ≠ b → x ≠ c →
      ∀ y, f.index y < f.index x ↔ g.index y < g.index x)
    (lmargin : f.lower + m ≤ f.index a)
    (rmargin : f.index c + m ≤ f.upper) :
    ∃ i j : ℕ, (∀ k < m, word (i+k) = word (j+k)) ∧
      (word (i+m) = tag a ∧ word (i+m+1) = tag b ∧ word (i+m+2) = tag c) ∧
      (word (j+m) = tag c ∧ word (j+m+1) = tag b ∧ word (j+m+2) = tag a) ∧
      (∀ k < m, word ((i+m+3)+k) = word ((j+m+3)+k)) := by
  classical
  have centerF1 : f.index b = f.index a+1 := by
    apply adjacent_of_no_between f hf1
    intro x hl hu
    by_cases ha : x=a
    · subst x
      omega
    by_cases hb : x=b
    · subst x
      omega
    by_cases hc : x=c
    · subst x
      omega
    rcases outside x ha hb hc with H | H <;> omega
  have centerF2 : f.index c = f.index b+1 := by
    apply adjacent_of_no_between f hf2
    intro x hl hu
    by_cases ha : x=a
    · subst x
      omega
    by_cases hb : x=b
    · subst x
      omega
    by_cases hc : x=c
    · subst x
      omega
    rcases outside x ha hb hc with H | H <;> omega
  have centerG1 : g.index b = g.index c+1 := by
    apply adjacent_of_no_between g hg1
    intro x hl hu
    by_cases ha : x=a
    · subst x
      omega
    by_cases hb : x=b
    · subst x
      omega
    by_cases hc : x=c
    · subst x
      omega
    rcases outside x ha hb hc with H | H <;> omega
  have centerG2 : g.index a = g.index b+1 := by
    apply adjacent_of_no_between g hg2
    intro x hl hu
    by_cases ha : x=a
    · subst x
      omega
    by_cases hb : x=b
    · subst x
      omega
    by_cases hc : x=c
    · subst x
      omega
    rcases outside x ha hb hc with H | H <;> omega
  have leftRank : rankIn f.index a = rankIn g.index c := by
    unfold rankIn
    congr 1
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases ha : x=a
    · subst x
      omega
    by_cases hb : x=b
    · subst x
      omega
    by_cases hc : x=c
    · subst x
      omega
    rcases outside x ha hb hc with H | H <;> omega
  rw [f.rank, g.rank] at leftRank
  have compare {k : ℕ} (hlo : f.lower ≤ k) (hhi : k ≤ f.upper)
      (away : k < f.index a ∨ f.index c < k) :
      word k = word (g.index c +(k-f.index a) - (f.index a-k)) := by
    obtain ⟨x,hx⟩ := f.coverage k hlo hhi
    have hneA : x ≠ a := by rintro rfl; omega
    have hneB : x ≠ b := by rintro rfl; omega
    have hneC : x ≠ c := by rintro rfl; omega
    have same := rankIn_same f.index g.index x (stable x hneA hneB hneC)
    rw [f.rank, g.rank, hx] at same
    have newIndex : g.index x = g.index c +(k-f.index a) - (f.index a-k) := by
      have l1 := (f.bounds a).1
      have l2 := (g.bounds c).1
      have l3 := (g.bounds x).1
      omega
    rw [← newIndex, ←hx, f.label, g.label]
  let i := f.index a-m
  let j := g.index c-m
  have im : i+m = f.index a := by omega
  have jm : j+m = g.index c := by
    have l1 := (f.bounds a).1
    have l2 := (g.bounds c).1
    omega
  refine ⟨i,j,?_,?_,?_,?_⟩
  · intro k hk
    have equal := compare (k := i+k) (by omega) (by have h := (f.bounds a).2; omega) (Or.inl (by omega))
    convert equal using 1
    congr 1
    omega
  · rw [im, ← centerF1, show f.index a+2=f.index c by omega]
    exact ⟨f.label a, f.label b, f.label c⟩
  · rw [jm, ← centerG1, show g.index c+2=g.index a by omega]
    exact ⟨g.label c, g.label b, g.label a⟩
  · intro k hk
    have equal := compare (k := i+m+3+k) (by have h := (f.bounds a).1; omega) (by omega) (Or.inr (by omega))
    convert equal using 1
    congr 1
    omega

end PrimeMerge

#print axioms PrimeMerge.words_from_reversed_centers
