import ThreePrimeWord
import GeneralReversedWindow

open Finset

namespace PrimeMerge

theorem even_prime_word_has_blocks {P : Finset ℕ} (primes : ∀ p ∈ P, p.Prime)
    (h₂ : 2 ∈ P) (evenCard : Even P.card) :
    HasDistinctSeparatedBlocks (base primes ⟨2,h₂⟩) := by
  let hP : P.Nonempty := ⟨2,h₂⟩
  change HasDistinctSeparatedBlocks (base primes hP)
  classical
  intro m
  let p₀ : P := ⟨hP.choose,hP.choose_spec⟩
  have pos (p : P) : 0 < periods P p := clockPeriod_pos (primes p p.property)
  obtain ⟨T,hT,boundary⟩ := choose_window_boundary (periods P) ((m+1 : ℕ)*periods P p₀)
  have Tpos : 0 < T := lt_of_le_of_lt (by positivity [pos p₀]) hT
  obtain ⟨K,ε,εpos,cutoff,stable⟩ := clock_window_tolerance (periods P) pos boundary
  let : Finite (WindowKeys P T) := finite_windowKeys P cutoff
  let : Fintype (WindowKeys P T) := Fintype.ofFinite _
  obtain ⟨cut,cutGt⟩ := exists_nat_gt T
  obtain ⟨s,hs,e₁,close₁⟩ := arbitrarily_late_clock_alignment (periods P) pos cut
    (by linarith : 0 < ε/3)
  obtain ⟨t,ht,e₂,reflect,reverse⟩ := late_clock_reflection_preserves_reversed_order
    (periods P) pos s cut e₁ (by linarith : 0 < ε/3)
  let δ₁ := timeOffset s e₁
  let δ₂ := timeOffset t e₂
  have small₁ (p : P) : |δ₁ p| < ε := (close₁ p).trans (by linarith)
  have small₂ (p : P) : |δ₂ p| < ε := by
    have hs₁ := close₁ p
    have hr := reflect p
    change |δ₁ p| < ε/3 at hs₁
    change |δ₂ p+δ₁ p| < ε/3 at hr
    have eq : δ₂ p = δ₂ p+δ₁ p - δ₁ p := by ring
    rw [eq]
    have tri := abs_sub (δ₂ p+δ₁ p) (δ₁ p)
    linarith
  obtain ⟨f,hf⟩ := realize_window primes hP Tpos s
    (cutGt.le.trans (by exact_mod_cast hs)) e₁ (stable δ₁ small₁).1
  obtain ⟨g,hg⟩ := realize_window primes hP Tpos t
    (cutGt.le.trans (by exact_mod_cast ht)) e₂ (stable δ₂ small₂).1
  have clockKey (x : WindowKeys P T) := cutoff x.val x.property.1 x.property.2
  have fOrder (x y : WindowKeys P T) :
      f.index x < f.index y ↔ shifted (periods P) δ₁ x.val < shifted (periods P) δ₁ y.val := by
    rw [← hf, ← hf, sub_lt_sub_iff_right]
    rw [(event_log_order primes hP).lt_iff_lt]
    omega
  have gOrder (x y : WindowKeys P T) :
      g.index x < g.index y ↔ shifted (periods P) δ₂ x.val < shifted (periods P) δ₂ y.val := by
    rw [← hg, ← hg, sub_lt_sub_iff_right]
    rw [(event_log_order primes hP).lt_iff_lt]
    omega
  let time (x : WindowKeys P T) := unshifted (periods P) x.val
  have order {x y : WindowKeys P T} (lt : time x < time y) :
      f.index x < f.index y ∧ g.index x < g.index y :=
    ⟨(fOrder x y).mpr ((stable δ₁ small₁).2 x.val y.val (clockKey x) (clockKey y) lt),
     (gOrder x y).mpr ((stable δ₂ small₂).2 x.val y.val (clockKey x) (clockKey y) lt)⟩
  let central (p : P) : WindowKeys P T := ⟨(0,p),by simp [unshifted,Tpos]⟩
  have zero (p : P) : time (central p) = 0 := by simp [time,central,unshifted]
  have centralInj : Function.Injective central := by
    intro a b h
    exact congrArg (fun x : WindowKeys P T => x.val.2) h

  have zeroKey {x : WindowKeys P T} (hx : time x = 0) : x.val.1 = 0 := by
    unfold time unshifted at hx
    exact_mod_cast (mul_eq_zero.mp hx).resolve_right (pos _).ne'
  have keyEq {x : WindowKeys P T} (hx : time x = 0) : x = central x.val.2 :=
    Subtype.ext (Prod.ext (zeroKey hx) rfl)
  have agree {x : WindowKeys P T} (hx : time x ≠ 0) (y : WindowKeys P T) :
      f.index y < f.index x ↔ g.index y < g.index x := by
    rcases lt_trichotomy (time y) (time x) with lt | eq | gt
    · exact iff_of_true (order lt).1 (order lt).2
    · rcases unshifted_eq_of_distinct_primes primes eq with same | ⟨_,hz⟩
      · have equal : y = x := Subtype.ext same
        simp [equal]
      · apply (hx _).elim
        simp [time,unshifted,hz]
    · exact iff_of_false (not_lt_of_gt (order gt).1) (not_lt_of_gt (order gt).2)
  have centersRev {x y : WindowKeys P T} (hx : time x = 0) (hy : time y = 0) :
      f.index x < f.index y ↔ g.index y < g.index x := by
    rw [keyEq hx, keyEq hy]
    constructor
    · intro h
      apply (gOrder _ _).mpr
      have old := (fOrder _ _).mp h
      simp only [central,shifted,unshifted,Int.cast_zero,zero_mul,zero_add] at old ⊢
      have hn := reverse x.val.2 y.val.2 (by dsimp [δ₁,timeOffset] at old; linarith)
      dsimp [δ₂,timeOffset]
      linarith
    · intro h
      rcases lt_trichotomy (f.index (central x.val.2)) (f.index (central y.val.2)) with lt | eq | gt
      · exact lt
      · have same := f.injective eq
        rw [same] at h
        exact (lt_irrefl _ h).elim
      · have old := (fOrder _ _).mp gt
        simp only [central,shifted,unshifted,Int.cast_zero,zero_mul,zero_add] at old
        have new := reverse y.val.2 x.val.2 (by dsimp [δ₁,timeOffset] at old; linarith)
        apply (h.asymm ((gOrder _ _).mpr ?_)).elim
        simp only [central,shifted,unshifted,Int.cast_zero,zero_mul,zero_add]
        dsimp [δ₂,timeOffset]
        linarith
  have flankIn (k : Fin m) : (k.val+1 : ℝ) * periods P p₀ < T := by
    have coeff : (k.val+1 : ℝ) ≤ (m+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ k.isLt.le
    exact (mul_le_mul_of_nonneg_right coeff (pos p₀).le).trans_lt hT
  let leftKey (k : Fin m) : WindowKeys P T := ⟨(-((k.val : ℤ)+1),p₀), by
    have upper := flankIn k
    have lo : 0 < ((k.val : ℝ)+1) * periods P p₀ := by positivity [pos p₀]
    simp only [unshifted,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one]
    constructor <;> nlinarith⟩
  let rightKey (k : Fin m) : WindowKeys P T := ⟨((k.val : ℤ)+1,p₀), by
    have upper := flankIn k
    have lo : 0 < ((k.val : ℝ)+1) * periods P p₀ := by positivity [pos p₀]
    simp only [unshifted,Int.cast_add,Int.cast_natCast,Int.cast_one]
    exact ⟨by linarith,upper⟩⟩
  have leftInject : Function.Injective leftKey := by
    intro x y he
    have h := congrArg (fun t : WindowKeys P T => t.val.1) he
    change -((x.val : ℤ)+1) = -((y.val : ℤ)+1) at h
    exact Fin.ext (by omega)
  have rightInject : Function.Injective rightKey := by
    intro x y he
    have h := congrArg (fun t : WindowKeys P T => t.val.1) he
    change (x.val : ℤ)+1 = (y.val : ℤ)+1 at h
    exact Fin.ext (by omega)

  have left_lt (k : Fin m) : time (leftKey k) < 0 := by
    dsimp [time,leftKey,unshifted]
    rw [Int.cast_neg]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by push_cast; positivity)) (pos p₀)
  have right_lt (k : Fin m) : 0 < time (rightKey k) := by
    dsimp [time,rightKey,unshifted]
    exact mul_pos (by push_cast; positivity) (pos p₀)
  obtain ⟨i,j,l,hl,hi,hj,hr,hLen,hTags,hNodup⟩ := reversed_window f g time m
    order agree centersRev ⟨leftKey,leftInject⟩ ⟨rightKey,rightInject⟩ left_lt right_lt
  have cset : (Finset.univ : Finset (WindowKeys P T)).filter (fun x => time x = 0) =
      (Finset.univ : Finset P).image central := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun hx => ⟨x.val.2, (keyEq hx).symm⟩, fun ⟨q, hq⟩ => hq ▸ zero q⟩
  have len : l.length = P.card := by
    rw [hLen, cset, card_image_of_injective _ centralInj, card_univ, Fintype.card_coe]
  have tagEq (x : WindowKeys P T) : keyTag x = x.val.2.val := rfl
  have tagIn {p : ℕ} (hp : p ∈ l) : p ∈ P := by
    obtain ⟨x, _, h⟩ := (hTags p).mp hp
    exact (tagEq x ▸ h) ▸ x.val.2.property
  have two : 2 ∈ l := (hTags 2).mpr ⟨central ⟨2,h₂⟩, zero _, rfl⟩
  have nd : l.Nodup := hNodup (by
    intro x y hx hy same
    rw [keyEq hx, keyEq hy]
    exact congrArg central (Subtype.ext same))
  refine ⟨i,j,l,l.reverse,(List.length_reverse).symm,(List.prod_reverse l).symm,?_,hl,hi,hj,hr⟩
  obtain ⟨before, after, rfl⟩ := List.append_of_mem two
  have odd_before {p : ℕ} (hp : p ∈ before) : p % 2 = 1 := by
    have hp' : p ∈ before ++ 2 :: after := List.mem_append_left _ hp
    have ne : p ≠ 2 := by
      rintro rfl
      exact (List.nodup_append'.mp nd).2.2 hp (by simp)
    obtain ⟨k,hk⟩ := (primes p (tagIn hp')).odd_of_ne_two ne
    omega
  have odd_after {p : ℕ} (hp : p ∈ after) : p % 2 = 1 := by
    have hp' : p ∈ before ++ 2 :: after := List.mem_append_right _ (by simp [hp])
    have ne : p ≠ 2 := by
      rintro rfl
      exact (List.nodup_cons.mp (List.nodup_append'.mp nd).2.1).1 hp
    obtain ⟨k,hk⟩ := (primes p (tagIn hp')).odd_of_ne_two ne
    omega
  exact reversal_offset_ne_of_even_length_of_two before after (len ▸ evenCard)
    (fun _ => odd_before) (fun _ => odd_after)

end PrimeMerge

/-- The admitted distinct-denominator series for even-cardinality prime sets containing two. -/
theorem erdos269_distinct_even_prime_sets_containing_two :
    ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) → 2 ∈ P → Even P.card →
      let a : ℕ → ℕ := Nat.nth (fun n : ℕ =>
        0 < n ∧ ∀ p : ℕ, Nat.Prime p → p ∣ n → p ∈ P)
      let prefixLcm : ℕ → ℕ := fun n => (Finset.range (n + 1)).lcm a
      Irrational (tsum (fun n : ℕ =>
        if n = 0 ∨ prefixLcm (n - 1) < prefixLcm n then
          (1 : ℝ) / (prefixLcm n : ℝ)
        else 0)) := by
  intro P primes h₂ hEven
  let hP : P.Nonempty := ⟨2,h₂⟩
  change Irrational (PrimeMerge.distinctSeries P)
  rw [PrimeMerge.distinctSeries_eq primes hP]
  have hbase (n : ℕ) : 2 ≤ PrimeMerge.base primes hP n :=
    (primes _ (PrimeMerge.base_mem primes hP n)).two_le
  have h := PrimeMerge.irrational_of_distinct_separated_blocks _ hbase
    (PrimeMerge.even_prime_word_has_blocks primes h₂ hEven) _
    (fun n => (PrimeMerge.geometricTail_properties hbase n).1)
    (PrimeMerge.geometricTail_step hbase)
  simpa using h.intCast_add 1

#print axioms PrimeMerge.even_prime_word_has_blocks
#print axioms erdos269_distinct_even_prime_sets_containing_two
