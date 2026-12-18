import WindowWords
import EvenPrimeReversal

open Finset

namespace PrimeMerge

private theorem window_size {I : Type*} [Fintype I] {tag : I → ℕ} {word : ℕ → ℕ}
    (f : IndexedWindow tag word) : Fintype.card I = f.upper + 1 - f.lower := by
  classical
  have eq : (univ : Finset I).image f.index = Icc f.lower f.upper := by
    ext k
    simpa only [mem_image, mem_univ, true_and, mem_Icc] using
      ⟨fun ⟨x, hx⟩ => hx ▸ f.bounds x, fun ⟨lo, hi⟩ => f.coverage k lo hi⟩
  simpa [card_image_of_injective _ f.injective, Nat.card_Icc] using congrArg card eq

private theorem filter_rank_add {I : Type*} [Fintype I] (f : I → ℕ) (x : I)
    (left center : Finset I) (dis : Disjoint left center)
    (before : ∀ y, f y < f x ↔ y ∈ left ∨ y ∈ center ∧ f y < f x) :
    rankIn f x = left.card + (center.filter (fun y => f y < f x)).card := by
  classical
  have eq : (univ : Finset I).filter (fun y => f y < f x) =
      left ∪ center.filter (fun y => f y < f x) := by
    ext y
    simpa only [mem_filter, mem_univ, true_and, mem_union] using before y
  unfold rankIn
  rw [eq, card_union_of_disjoint (dis.mono_right (filter_subset _ _))]

theorem reversed_window {I : Type*} [Fintype I] {tag : I → ℕ} {word : ℕ → ℕ}
    (f g : IndexedWindow tag word) (clock : I → ℝ) (m : ℕ)
    (order : ∀ {x y}, clock x < clock y → f.index x < f.index y ∧ g.index x < g.index y)
    (stable : ∀ {x}, clock x ≠ 0 → ∀ y, f.index y < f.index x ↔ g.index y < g.index x)
    (reverse : ∀ {x y}, clock x = 0 → clock y = 0 →
      (f.index x < f.index y ↔ g.index y < g.index x))
    (leftKey rightKey : Fin m ↪ I)
    (leftTime : ∀ k, clock (leftKey k) < 0) (rightTime : ∀ k, 0 < clock (rightKey k)) :
    ∃ i j : ℕ, ∃ l : List ℕ,
      (∀ k < m, word (i+k) = word (j+k)) ∧
      (∀ k : Fin l.length, word (i+m+k.val) = l[k.val]) ∧
      (∀ k : Fin l.reverse.length, word (j+m+k.val) = l.reverse[k.val]) ∧
      (∀ k < m, word (i+m+l.length+k) = word (j+m+l.reverse.length+k)) ∧
      l.length = ((univ : Finset I).filter (fun x => clock x = 0)).card ∧
      (∀ p, p ∈ l ↔ ∃ x, clock x = 0 ∧ tag x = p) ∧
      ((∀ {x y}, clock x = 0 → clock y = 0 → tag x = tag y → x = y) → l.Nodup) := by
  classical
  let L := (univ : Finset I).filter (fun x => clock x < 0)
  let C := (univ : Finset I).filter (fun x => clock x = 0)
  let R := (univ : Finset I).filter (fun x => 0 < clock x)
  have lmem {x : I} : x ∈ L ↔ clock x < 0 := by simp [L]
  have cmem {x : I} : x ∈ C ↔ clock x = 0 := by simp [C]
  have rmem {x : I} : x ∈ R ↔ 0 < clock x := by simp [R]
  have ldis : Disjoint L C := disjoint_left.mpr fun x hl hc => (lmem.mp hl).ne (cmem.mp hc)
  have rdis : Disjoint (L ∪ C) R := by
    refine disjoint_left.mpr fun x h hr => ?_
    rcases mem_union.mp h with hl | hc
    · exact (not_lt_of_gt (lmem.mp hl)) (rmem.mp hr)
    · exact (rmem.mp hr).ne' (cmem.mp hc)
  have total : L.card + C.card + R.card = Fintype.card I := by
    have h : L ∪ C ∪ R = univ := by
      ext x
      simp only [mem_union, lmem, cmem, rmem, mem_univ, iff_true]
      rcases lt_trichotomy (clock x) 0 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [← card_union_of_disjoint ldis, ← card_union_of_disjoint rdis, h, card_univ]
  have leftEnough : m ≤ L.card := by
    rw [← Fintype.card_fin m, ← card_univ, ← card_map leftKey]
    exact card_le_card (fun x hx => by
      obtain ⟨k, _, rfl⟩ := mem_map.mp hx
      exact lmem.mpr (leftTime k))
  have rightEnough : m ≤ R.card := by
    rw [← Fintype.card_fin m, ← card_univ, ← card_map rightKey]
    exact card_le_card (fun x hx => by
      obtain ⟨k, _, rfl⟩ := mem_map.mp hx
      exact rmem.mpr (rightTime k))
  let a := f.lower + L.card
  let b := g.lower + L.card
  have fSize := window_size f
  have gSize := window_size g
  have frange {k : ℕ} (hk : k < C.card + R.card) : a+k ≤ f.upper := by
    dsimp [a]
    omega
  have fLeft {x : I} (hx : clock x < 0) : f.index x < a := by
    have hle : ((univ : Finset I).filter fun y => f.index y < f.index x).card < L.card := by
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro y hy
        have h := (mem_filter.mp hy).2
        exact lmem.mpr (lt_of_not_ge (fun hge => (order (hx.trans_le hge)).1.not_gt h))
      · intro he
        have hm : x ∈ L := lmem.mpr hx
        rw [← he] at hm
        exact (lt_irrefl _) ((mem_filter.mp hm).2)
    have h := f.rank x
    change rankIn f.index x < L.card at hle
    rw [h] at hle
    have := (f.bounds x).1
    omega
  have fRight {x : I} (hx : 0 < clock x) : a + C.card ≤ f.index x := by
    have hl : L ∪ C ⊆ (univ : Finset I).filter (fun y => f.index y < f.index x) := by
      intro y hy
      apply mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hy with hl | hc
      · exact (order ((lmem.mp hl).trans hx)).1
      · exact (order ((cmem.mp hc) ▸ hx)).1
    have h := card_le_card hl
    rw [card_union_of_disjoint ldis] at h
    change L.card + C.card ≤ rankIn f.index x at h
    rw [f.rank] at h
    have := (f.bounds x).1
    omega
  have rankF {x : I} (hx : clock x = 0) :
      f.index x = a + (C.filter (fun y => f.index y < f.index x)).card := by
    have h := filter_rank_add f.index x L C ldis (fun y => by
      rcases lt_trichotomy (clock y) 0 with h | h | h
      · simp [lmem, h, (order (hx ▸ h)).1]
      · simp [lmem, cmem, h]
      · simp [lmem, cmem, h.ne', h.not_gt, (order (hx ▸ h)).1.not_gt])
    rw [f.rank] at h
    have := (f.bounds x).1
    omega
  have rankG {x : I} (hx : clock x = 0) :
      g.index x = b + (C.filter (fun y => f.index x < f.index y)).card := by
    have h := filter_rank_add g.index x L C ldis (fun y => by
      rcases lt_trichotomy (clock y) 0 with h | h | h
      · simp [lmem, h, (order (hx ▸ h)).2]
      · simp [lmem, cmem, h]
      · simp [lmem, cmem, h.ne', h.not_gt, (order (hx ▸ h)).2.not_gt])
    rw [g.rank] at h
    have eq : C.filter (fun y => g.index y < g.index x) =
        C.filter (fun y => f.index x < f.index y) := by
      ext y
      simp only [mem_filter]
      exact and_congr_right (fun hy => (reverse hx (cmem.mp hy)).symm)
    rw [eq] at h
    have := (g.bounds x).1
    omega
  have centerAt {k : ℕ} (hk : k < C.card) : ∃ x, clock x = 0 ∧ f.index x = a+k := by
    obtain ⟨x, hx⟩ := f.coverage (a+k) (by dsimp [a]; omega) (frange (by omega))
    refine ⟨x, ?_, hx⟩
    rcases lt_trichotomy (clock x) 0 with h | h | h
    · have := fLeft h
      omega
    · exact h
    · have := fRight h
      omega
  have centerBounds {x : I} (hx : clock x = 0) : a ≤ f.index x ∧ f.index x < a+C.card := by
    have less : (C.filter (fun y => f.index y < f.index x)).card < C.card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun he => by
        have hm := cmem.mpr hx
        rw [← he] at hm
        exact (lt_irrefl _) ((mem_filter.mp hm).2)⟩)
    rw [rankF hx]
    omega
  have centerFlip {x : I} (hx : clock x = 0) :
      f.index x - a + (g.index x - b) + 1 = C.card := by
    rw [rankF hx, rankG hx, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    let D := C.filter (fun y => f.index y < f.index x)
    let E := C.filter (fun y => f.index x < f.index y)
    have dis : Disjoint D E := disjoint_left.mpr fun y hd he =>
      ((mem_filter.mp hd).2.trans (mem_filter.mp he).2).false
    have hxD : x ∉ D ∪ E := by simp [D, E]
    have eq : insert x (D ∪ E) = C := by
      ext y
      simp only [mem_insert, mem_union, D, E, mem_filter]
      by_cases h : y = x
      · simp [h, cmem.mpr hx]
      · have hn : f.index y ≠ f.index x := fun he => h (f.injective he)
        rcases lt_or_gt_of_ne hn with hlt | hgt
        · simp [h, hlt, hlt.not_gt]
        · simp [h, hgt, hgt.not_gt]
    have h := congrArg Finset.card eq
    rw [card_insert_of_notMem hxD, card_union_of_disjoint dis] at h
    exact h
  have compare {k : ℕ} (lo : f.lower ≤ k) (hi : k ≤ f.upper)
      (away : k < a ∨ a + C.card ≤ k) : word k = word (g.lower + (k-f.lower)) := by
    obtain ⟨x, hx⟩ := f.coverage k lo hi
    have hx0 : clock x ≠ 0 := by
      intro hz
      obtain ⟨h₁,h₂⟩ := centerBounds hz
      omega
    have h := rankIn_same f.index g.index x (stable hx0)
    rw [f.rank, g.rank, hx] at h
    have hg : g.index x = g.lower + (k-f.lower) := by
      have := (g.bounds x).1
      omega
    rw [← hg, ← hx, f.label, g.label]
  let l := List.ofFn (fun k : Fin C.card => word (a+k.val))
  have length : l.length = C.card := by simp [l]
  have repr (k : Fin l.length) : l[k.val] = word (a+k.val) := by simp [l]
  have ia : a-m+m = a := by dsimp [a]; omega
  have jb : b-m+m = b := by dsimp [b]; omega
  refine ⟨a-m,b-m,l,?_,?_,?_,?_,length,?_,?_⟩
  · intro k hk
    have lo : f.lower ≤ a-m+k := by dsimp [a]; omega
    have hi : a-m+k ≤ f.upper := by dsimp [a]; omega
    have eq := compare lo hi (Or.inl (by omega))
    convert eq using 1
    congr 1
    dsimp [a,b]
    omega
  · intro k
    rw [ia, repr]
  · intro k
    have hkl : k.val < C.card := by simpa [length] using k.isLt
    obtain ⟨x, hx, hfx⟩ := centerAt (k := C.card - 1 - k.val) (by omega)
    have hflip := centerFlip hx
    have hg : g.index x = b + k.val := by
      have := rankG hx
      omega
    rw [jb, ← hg, g.label]
    rw [List.getElem_reverse, repr ⟨l.length-1-k.val, by rw [length]; omega⟩]
    change tag x = word (a + (l.length - 1 - k.val))
    rw [length, ← hfx, f.label]
  · intro k hk
    simp only [ia,jb,List.length_reverse,length]
    have lo : f.lower ≤ a+C.card+k := by dsimp [a]; omega
    have hi : a+C.card+k ≤ f.upper := by
      rw [Nat.add_assoc]
      exact frange (by omega)
    have eq := compare lo hi (Or.inr (by omega))
    convert eq using 1
    congr 1
    dsimp [a,b]
    omega
  · intro p
    constructor
    · intro hp
      obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨x,hx,hf⟩ := centerAt (k := k) (by simpa [length] using hk)
      have hre := repr ⟨k,hk⟩
      change l[k] = word (a+k) at hre
      rw [← hf, f.label] at hre
      exact ⟨x,hx,hre.symm.trans he⟩
    · rintro ⟨x,hx,rfl⟩
      have bounds := centerBounds hx
      let k : Fin l.length := ⟨f.index x-a, by rw [length]; omega⟩
      apply List.mem_iff_getElem.mpr
      refine ⟨k.val,k.isLt,?_⟩
      rw [repr k, show a+k.val=f.index x by dsimp [k]; omega, f.label]
  · intro hinj
    apply List.nodup_iff_injective_get.mpr
    intro j k he
    have hj : j.val < C.card := by simpa [length] using j.isLt
    have hk : k.val < C.card := by simpa [length] using k.isLt
    obtain ⟨x,hx,hfx⟩ := centerAt hj
    obtain ⟨y,hy,hfy⟩ := centerAt hk
    have same : tag x = tag y := by
      change l[j.val] = l[k.val] at he
      rw [repr j, repr k, ← hfx, ← hfy, f.label, f.label] at he
      exact he
    have eq := hinj hx hy same
    apply Fin.ext
    rw [eq, hfy] at hfx
    omega

end PrimeMerge

#print axioms PrimeMerge.reversed_window
