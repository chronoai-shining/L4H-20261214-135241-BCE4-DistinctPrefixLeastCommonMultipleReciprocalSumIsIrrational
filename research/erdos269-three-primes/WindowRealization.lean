import WindowWords
import PowerLabels

open Finset

namespace PrimeMerge

noncomputable def periods (P : Finset ℕ) (p : P) : ℝ := clockPeriod (p : ℕ)

def WindowKeys (P : Finset ℕ) (T : ℝ) :=
  {x : ℤ × P // -T < unshifted (periods P) x ∧ unshifted (periods P) x < T}

def keyTag {P : Finset ℕ} {T : ℝ} (x : WindowKeys P T) : ℕ := x.val.2

noncomputable def timeOffset {P : Finset ℕ} (center : ℕ) (exp : P → ℤ) (p : P) : ℝ :=
  (exp p : ℝ) * periods P p - (center : ℝ)

theorem assemble_clock_time {P : Finset ℕ} (center : ℕ) (exp : P → ℤ) (x : ℤ × P) :
    shifted (periods P) (timeOffset center exp) x =
      ((x.1 + exp x.2 : ℤ) : ℝ) * periods P x.2 - center := by
  simp only [shifted, unshifted, timeOffset, Int.cast_add]
  ring

theorem realize_window {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty)
    {T : ℝ} (Tpos : 0 < T) (center : ℕ) (late : T ≤ (center : ℝ)) (exp : P → ℤ)
    [Fintype (WindowKeys P T)]
    (same : ∀ x : ℤ × P,
      (-T < shifted (periods P) (timeOffset center exp) x ∧
        shifted (periods P) (timeOffset center exp) x < T) ↔
      (-T < unshifted (periods P) x ∧ unshifted (periods P) x < T)) :
    ∃ f : IndexedWindow (@keyTag P T) (base primes hP),
      ∀ x, Real.log (event P (f.index x+1) : ℝ) - (center : ℝ) =
        shifted (periods P) (timeOffset center exp) x.val := by
  classical
  let localTime (x : WindowKeys P T) := shifted (periods P) (timeOffset center exp) x.val
  have inWindow (x : WindowKeys P T) : -T < localTime x ∧ localTime x < T := (same x.val).mpr x.property
  have mkIndex (x : WindowKeys P T) :
      ∃ n : ℕ,
        Real.log (event P (n+1) : ℝ) - (center : ℝ) = localTime x ∧
        base primes hP n = keyTag x := by
    let p := x.val.2
    let k := x.val.1 + exp p
    have ht : localTime x = ((k : ℤ) : ℝ) * periods P p - center := assemble_clock_time center exp x.val
    have hpos := (inWindow x).1
    rw [ht] at hpos
    have hlP : 0 < periods P p := clockPeriod_pos (primes p p.property)
    have hmul : 0 < ((k : ℤ) : ℝ) * periods P p := by linarith
    have hReal : 0 < (k : ℝ) := (mul_pos_iff_of_pos_right hlP).mp hmul
    have hInt : 0 < k := by exact_mod_cast hReal
    have hNat : 0 < k.toNat := by omega
    obtain ⟨n,hn,hn'⟩ := baseIndex_for_power primes hP p.property hNat
    refine ⟨n,?_,hn'⟩
    have cast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hInt.le
    rw [hn, log_power_value, ht, cast]
    rfl
  choose idx hidx using mkIndex
  have label (x : WindowKeys P T) := (hidx x).2
  have time (x : WindowKeys P T) := (hidx x).1
  have order : StrictMono (fun j : ℕ => Real.log (event P (j+1) : ℝ) - (center : ℝ)) :=
    fun a b hab => sub_lt_sub_right (event_log_order primes hP (Nat.succ_lt_succ hab)) _
  have inj : Function.Injective idx := by
    intro x y h
    apply Subtype.ext
    have labels : keyTag x = keyTag y := (label x).symm.trans (h ▸ label y)
    obtain ⟨⟨xk,xp⟩,hx⟩ := x
    obtain ⟨⟨yk,yp⟩,hy⟩ := y
    have samePrime : xp = yp := Subtype.ext labels
    subst yp
    have sameTime := (time ⟨(xk,xp),hx⟩).symm.trans (h ▸ time ⟨(yk,xp),hy⟩)
    change shifted (periods P) (timeOffset center exp) (xk,xp) =
      shifted (periods P) (timeOffset center exp) (yk,xp) at sameTime
    simp only [shifted, unshifted, add_left_inj] at sameTime
    have sameK : xk = yk := by
      have hd := (mul_right_cancel₀ (clockPeriod_pos (primes xp xp.property)).ne' sameTime)
      exact_mod_cast hd
    simp [sameK]
  let ranks := Finset.univ.image idx
  have hNonempty := hP
  obtain ⟨p,hp⟩ := hNonempty
  have rankNonempty : ranks.Nonempty := by
    have hx : -T < unshifted (periods P) (0,⟨p,hp⟩) ∧
        unshifted (periods P) (0,⟨p,hp⟩) < T := by
      simp [unshifted,Tpos]
    exact ⟨idx ⟨(0,⟨p,hp⟩),hx⟩,mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩
  let lo := ranks.min' rankNonempty
  let hi := ranks.max' rankNonempty
  have bounds (x : WindowKeys P T) : lo ≤ idx x ∧ idx x ≤ hi := by
    have hm : idx x ∈ ranks := mem_image.mpr ⟨x,mem_univ _,rfl⟩
    exact ⟨min'_le _ _ hm, le_max' _ _ hm⟩
  have coverage (j : ℕ) (loJ : lo ≤ j) (jHi : j ≤ hi) :
      ∃ x : WindowKeys P T, idx x = j := by
    obtain ⟨a,_,ha⟩ := mem_image.mp (min'_mem ranks rankNonempty)
    obtain ⟨b,_,hb⟩ := mem_image.mp (max'_mem ranks rankNonempty)
    have left : idx a ≤ j := ha ▸ loJ
    have right : j ≤ idx b := hb ▸ jHi
    let tj := Real.log (event P (j+1) : ℝ) - (center : ℝ)
    have hl := order.monotone left
    have hr := order.monotone right
    rw [time a] at hl
    rw [time b] at hr
    have timeWindow : -T < tj ∧ tj < T := ⟨(inWindow a).1.trans_le hl, hr.trans_lt (inWindow b).2⟩
    let q : P := ⟨base primes hP j,base_mem primes hP j⟩
    obtain ⟨k,hk,kLog⟩ := event_log_label primes hP j
    let x : ℤ × P := ((k : ℤ)-exp q,q)
    have xs : shifted (periods P) (timeOffset center exp) x = tj := by
      rw [assemble_clock_time]
      simp only [x, sub_add_cancel, Int.cast_natCast, tj]
      rw [← kLog]
      rfl
    let key : WindowKeys P T := ⟨x,(same x).mp ⟨xs ▸ timeWindow.1,xs ▸ timeWindow.2⟩⟩
    refine ⟨key,order.injective ?_⟩
    exact (time key).trans xs
  exact ⟨⟨idx,lo,hi,inj,bounds,coverage,label⟩,time⟩

end PrimeMerge

#print axioms PrimeMerge.realize_window
