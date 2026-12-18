import PhaseWindows

open Finset

namespace PrimeMerge

def rankIn {I : Type*} [Fintype I] (f : I → ℕ) (x : I) : ℕ :=
  ((univ : Finset I).filter (fun y => f y < f x)).card

theorem rankIn_eq_sub {I : Type*} [Fintype I] (f : I → ℕ) (hf : Function.Injective f)
    (a : ℕ) (hbound : ∀ y, a ≤ f y)
    (no_gap : ∀ x k, a ≤ k → k < f x → ∃ y, f y = k) (x : I) :
    rankIn f x = f x-a := by
  classical
  let before := (univ : Finset I).filter (fun y => f y < f x)
  have cover : before.image f = Ico a (f x) := by
    ext k
    simp only [before, mem_image, mem_filter, mem_univ, true_and, mem_Ico]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hbound y,hy⟩
    · rintro ⟨hlo,hhi⟩
      obtain ⟨y,rfl⟩ := no_gap x k hlo hhi
      exact ⟨y,hhi,rfl⟩
  have hcard := congrArg Finset.card cover
  rw [card_image_of_injective _ hf, Nat.card_Ico] at hcard
  exact hcard

theorem rankIn_same {I : Type*} [Fintype I] (f g : I → ℕ) (x : I)
    (preserve : ∀ y, f y < f x ↔ g y < g x) : rankIn f x = rankIn g x := by
  classical
  unfold rankIn
  have same : ((univ : Finset I).filter (fun y => f y < f x)) =
      ((univ : Finset I).filter (fun y => g y < g x)) := by
    ext y
    simpa only [mem_filter,mem_univ,true_and] using preserve y
  rw [same]

end PrimeMerge

#print axioms PrimeMerge.rankIn_eq_sub
