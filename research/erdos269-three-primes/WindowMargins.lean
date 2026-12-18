import ClockWindowBounds

open Finset

namespace PrimeMerge

theorem IndexedWindow.left_margin {I : Type*} {tag : I → ℕ} {word : ℕ → ℕ}
    (f : IndexedWindow tag word) (a : I) {m : ℕ} (before : Fin m → I)
    (injective : Function.Injective before) (lt : ∀ k, f.index (before k) < f.index a) :
    f.lower + m ≤ f.index a := by
  classical
  have hle : (univ.image (f.index ∘ before)) ⊆ Ico f.lower (f.index a) := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact mem_Ico.mpr ⟨(f.bounds (before i)).1, lt i⟩
  have hcard := card_le_card hle
  rw [card_image_of_injective _ (f.injective.comp injective), card_univ, Fintype.card_fin, Nat.card_Ico] at hcard
  have h := (f.bounds a).1
  omega

theorem IndexedWindow.right_margin {I : Type*} {tag : I → ℕ} {word : ℕ → ℕ}
    (f : IndexedWindow tag word) (a : I) {m : ℕ} (after : Fin m → I)
    (injective : Function.Injective after) (lt : ∀ k, f.index a < f.index (after k)) :
    f.index a + m ≤ f.upper := by
  classical
  have hle : (univ.image (f.index ∘ after)) ⊆ Ico (f.index a+1) (f.upper+1) := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact mem_Ico.mpr ⟨lt i, Nat.lt_succ_of_le (f.bounds (after i)).2⟩
  have hcard := card_le_card hle
  rw [card_image_of_injective _ (f.injective.comp injective), card_univ, Fintype.card_fin, Nat.card_Ico] at hcard
  have h := (f.bounds a).2
  omega

theorem three_centers {I : Type*} [Fintype I] (hc : Fintype.card I = 3)
    (r : I → ℕ) (inj : Function.Injective r) :
    ∃ a b c : I, r a < r b ∧ r b < r c ∧ ∀ i : I, i=a ∨ i=b ∨ i=c := by
  classical
  let values := (univ : Finset I).image r
  have hV : values.card = 3 := by
    rw [card_image_of_injective _ inj, card_univ, hc]
  let ordered := values.orderIsoOfFin hV
  have inValues (x : Fin 3) : ∃ i : I, r i = (ordered x : ℕ) := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (ordered x).property
    exact ⟨i,hi⟩
  obtain ⟨a,ha⟩ := inValues 0
  obtain ⟨b,hb⟩ := inValues 1
  obtain ⟨c,hc'⟩ := inValues 2
  refine ⟨a,b,c,?_,?_,?_⟩
  · rw [ha,hb]
    exact ordered.strictMono (by decide : (0 : Fin 3) < 1)
  · rw [hb,hc']
    exact ordered.strictMono (by decide : (1 : Fin 3) < 2)
  · intro i
    let ri : ↑values := ⟨r i, mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
    obtain ⟨k,hk⟩ := ordered.surjective ri
    have he : (ordered k : ℕ) = r i := congrArg (fun e : ↑values => e.val) hk
    fin_cases k
    · exact Or.inl (inj (he.symm.trans ha.symm))
    · exact Or.inr (Or.inl (inj (he.symm.trans hb.symm)))
    · exact Or.inr (Or.inr (inj (he.symm.trans hc'.symm)))

end PrimeMerge

#print axioms PrimeMerge.three_centers
