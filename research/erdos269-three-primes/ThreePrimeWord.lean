import WindowMargins

open Finset

namespace PrimeMerge

theorem unshifted_eq_of_distinct_primes {P : Finset ℕ} (primes : ∀ p ∈ P, p.Prime)
    {x y : ℤ × P} (eq : unshifted (periods P) x = unshifted (periods P) y) :
    x = y ∨ (x.1 = 0 ∧ y.1 = 0) := by
  rcases x with ⟨u,p⟩
  rcases y with ⟨v,q⟩
  by_cases hpq : p=q
  · subst q
    have h := mul_right_cancel₀ (clockPeriod_pos (primes p p.property)).ne' eq
    have huv : u = v := by exact_mod_cast h
    exact Or.inl (by simp [huv])
  · exact Or.inr (integer_log_powers_separate (primes p p.property)
      (primes q q.property) (fun h => hpq (Subtype.ext h)) eq)

theorem three_prime_word_has_reversals {P : Finset ℕ} (primes : ∀ p ∈ P, p.Prime)
    (hP : P.Nonempty) (three : P.card = 3) : ContainsSeparatedReversals (base primes hP) := by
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
  have clock (x : WindowKeys P T) := cutoff x.val x.property.1 x.property.2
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
    ⟨(fOrder x y).mpr ((stable δ₁ small₁).2 x.val y.val (clock x) (clock y) lt),
     (gOrder x y).mpr ((stable δ₂ small₂).2 x.val y.val (clock x) (clock y) lt)⟩
  let central (p : P) : WindowKeys P T := ⟨(0,p),by simp [unshifted,Tpos]⟩
  have zero (p : P) : time (central p) = 0 := by simp [time,central,unshifted]
  have centralInj : Function.Injective central := by
    intro a b h
    exact congrArg (fun x : WindowKeys P T => x.val.2) h
  have card : Fintype.card P = 3 := by simpa using three
  obtain ⟨p,q,u,f₁,f₂,allCenters⟩ := three_centers card (f.index ∘ central) (f.injective.comp centralInj)
  let a := central p
  let b := central q
  let c := central u
  have h₁ : f.index a < f.index b := f₁
  have h₂ : f.index b < f.index c := f₂
  have h₃ : g.index c < g.index b := by
    apply (gOrder c b).mpr
    have old := (fOrder b c).mp h₂
    simp only [b,c,central,shifted,unshifted,Int.cast_zero,zero_mul,zero_add] at old ⊢
    unfold δ₁ timeOffset at old
    unfold δ₂ timeOffset
    have h := reverse q u (by linarith)
    linarith
  have h₄ : g.index b < g.index a := by
    apply (gOrder b a).mpr
    have old := (fOrder a b).mp h₁
    simp only [a,b,central,shifted,unshifted,Int.cast_zero,zero_mul,zero_add] at old ⊢
    unfold δ₁ timeOffset at old
    unfold δ₂ timeOffset
    have h := reverse p q (by linarith)
    linarith
  have outer (x : WindowKeys P T) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) : x.val.1 ≠ 0 := by
    intro hx
    have key : x = central x.val.2 := Subtype.ext (Prod.ext hx rfl)
    rcases allCenters x.val.2 with h | h | h
    · exact ha (key.trans (congrArg central h))
    · exact hb (key.trans (congrArg central h))
    · exact hc (key.trans (congrArg central h))
  have sgn (x : WindowKeys P T) (hx : x.val.1 ≠ 0) : time x ≠ 0 := by
    unfold time unshifted
    exact mul_ne_zero (by exact_mod_cast hx) (pos _).ne'
  have outside (x : WindowKeys P T) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
      (f.index x < f.index a ∧ g.index x < g.index c) ∨
        (f.index c < f.index x ∧ g.index a < g.index x) := by
    rcases lt_or_gt_of_ne (sgn x (outer x ha hb hc)) with lt | gt
    · exact Or.inl ⟨(order (by simpa only [a,zero] using lt)).1,
        (order (by simpa only [c,zero] using lt)).2⟩
    · exact Or.inr ⟨(order (by simpa only [c,zero] using gt)).1,
        (order (by simpa only [a,zero] using gt)).2⟩
  have agree (x : WindowKeys P T) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) (y : WindowKeys P T) :
      f.index y < f.index x ↔ g.index y < g.index x := by
    rcases lt_trichotomy (time y) (time x) with lt | eq | gt
    · exact iff_of_true (order lt).1 (order lt).2
    · rcases unshifted_eq_of_distinct_primes primes eq with same | ⟨_,hx⟩
      · have equal : y = x := Subtype.ext same
        simp [equal]
      · exact (outer x ha hb hc hx).elim
    · exact iff_of_false (not_lt_of_gt (order gt).1) (not_lt_of_gt (order gt).2)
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
  have left_lt (k : Fin m) : time (leftKey k) < time a := by
    rw [show time a = 0 from zero p]
    dsimp [time,leftKey,unshifted]
    rw [Int.cast_neg]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by push_cast; positivity)) (pos p₀)
  have right_lt (k : Fin m) : time c < time (rightKey k) := by
    rw [show time c = 0 from zero u]
    dsimp [time,rightKey,unshifted]
    exact mul_pos (by push_cast; positivity) (pos p₀)
  have lmargin := f.left_margin a leftKey leftInject (fun k => (order (left_lt k)).1)
  have rmargin := f.right_margin c rightKey rightInject (fun k => (order (right_lt k)).1)
  have label_ne : keyTag a ≠ keyTag c := by
    intro he
    have h : p = u := Subtype.ext he
    have eq : a = c := congrArg central h
    exact (h₁.trans h₂).ne (congrArg f.index eq)
  obtain ⟨i,j,blocks⟩ := words_from_reversed_centers f g m
    h₁ h₂ h₃ h₄ outside agree lmargin rmargin
  exact ⟨i,j,keyTag a,keyTag b,keyTag c,label_ne,blocks⟩

end PrimeMerge

#print axioms PrimeMerge.three_prime_word_has_reversals
