/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SilentTwins
public import Solution.Theory.RA79.CyclicCover

/-!
# The three colours of silent probes

Silence means the absence of an outgoing ordered red comparison across
the ends. A triangle of silent probes colours the entire silent family,
even when other probes at the same end have crossings.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b a : ℕ}
  {P Q R : Ultrafilter X}

structure Quiet (M : code.Rep X) (b : ℕ) (P : Ultrafilter X) : Prop where
  far : AtEnd M b P
  silent : Silent M b P

def Miss (M : code.Rep X) (P Q : Ultrafilter X) := ¬ Red (first M P Q)

theorem Quiet.symm (k : Blue b) (p : Quiet M b P) (q : Quiet M b Q)
    (n : Miss M P Q) : Miss M Q P :=
  fun r ↦ n (q.silent.incoming p.silent k q.far r (separate M Q P))

theorem Quiet.trans (k : Blue b) (p : Quiet M b P) (q : Quiet M b Q)
    (r : Quiet M b R) (n : Miss M P Q) (m : Miss M Q R) : Miss M P R :=
  p.silent.trans q.silent r.silent k p.far q.far r.far n m

private theorem threeRed (h : Red a) (e : Joint M P Q a)
    (p : Red (first M P R)) (q : Red (first M Q R)) :
    first M Q R = a ∧ first M P R = 3 - a := by
  have t := e.after R
  rcases h with rfl|rfl <;> rcases p with u|u <;> rcases q with v|v <;>
    rw [u,v] at t ⊢ <;> first | contradiction | decide

structure Palette (M : code.Rep X) (b : ℕ) where
  blue : Blue b
  rep : Fin 3 → Ultrafilter X
  quiet : ∀ i, Quiet M b (rep i)
  plus : ∀ i, first M (rep i) (rep (i+1)) = 1
  minus : ∀ i, first M (rep i) (rep (i+2)) = 2

private theorem pattern (i j : Fin 3) : j = i ∨ j = i+1 ∨ j = i+2 :=
  (show ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2 by decide) i j

namespace Palette
variable (C : Palette M b) {i j : Fin 3}

theorem distinct (ne : i ≠ j) : Red (first M (C.rep i) (C.rep j)) := by
  rcases pattern i j with rfl|rfl|rfl
  · exact (ne rfl).elim
  · exact .inl (C.plus _)
  exact .inr (C.minus _)

theorem unique (p : Quiet M b P) (x : Miss M P (C.rep i)) (y : Miss M P (C.rep j)) :
    i = j := by
  by_contra ne
  exact Quiet.trans C.blue (C.quiet i) p (C.quiet j)
    (Quiet.symm C.blue p (C.quiet i) x) y (C.distinct ne)

theorem existsColour (P : Ultrafilter X) : ∃ i, Miss M P (C.rep i) := by
  by_contra! no
  have hit (i) : Red (first M P (C.rep i)) := of_not_not (no i)
  have h (i) : first M P (C.rep i) = 1 :=
    (threeRed (hit i) (separate M P (C.rep i)) (hit (i+1)) (.inl (C.plus i))).1.symm.trans
      (C.plus i)
  have u := (threeRed (hit 0) (separate M P (C.rep 0)) (hit 1) (.inl (C.plus 0))).2
  rw [h 1,h 0] at u
  contradiction

theorem row (p : Quiet M b P) (x : Miss M P (C.rep i)) :
    first M P (C.rep (i+1)) = 1 ∧ first M P (C.rep (i+2)) = 2 := by
  have hit {j} (ne : i ≠ j) : Red (first M P (C.rep j)) :=
    by_contra fun n ↦ ne (C.unique p x n)
  have u := hit (j := i+1) ((show ∀ i : Fin 3, i ≠ i+1 by decide) i)
  have v := hit (j := i+2) ((show ∀ i : Fin 3, i ≠ i+2 by decide) i)
  have a : first M (C.rep (i+1)) (C.rep (i+2)) = 1 := by
    rw [← (show ∀ i : Fin 3, i+1+1 = i+2 by decide) i]
    exact C.plus _
  obtain ⟨m,n⟩ := threeRed u (separate M P _) v (.inl a)
  rw [a] at m
  rw [← m] at n ⊢
  exact ⟨rfl,n⟩

theorem offDiagonal (p : Quiet M b P) (q : Quiet M b Q)
    (x : Miss M P (C.rep i)) (y : Miss M Q (C.rep j)) (ne : i ≠ j) :
    Red (first M P Q) := by
  by_contra n
  exact ne (C.unique p x (Quiet.trans C.blue p q (C.quiet j) n y))

theorem oriented (p : Quiet M b P) (q : Quiet M b Q)
    (x : Miss M P (C.rep i)) (y : Miss M Q (C.rep j))
    (r : Red a) (e : Joint M P Q a) :
    (j = i+1 ∧ a = 1) ∨ (j = i+2 ∧ a = 2) := by
  rcases pattern i j with rfl|rfl|rfl
  · exact (Quiet.trans C.blue q (C.quiet _) p y (Quiet.symm C.blue p (C.quiet _) x)
      (p.silent.incoming q.silent C.blue p.far r e)).elim
  · have u := (C.row q y).1
    rw [(show ∀ i : Fin 3, i+1+1 = i+2 by decide) i] at u
    exact .inl ⟨rfl,(threeRed r e (.inr (C.row p x).2) (.inl u)).1.symm.trans u⟩
  have u := (C.row q y).2
  rw [(show ∀ i : Fin 3, i+2+2 = i+1 by decide) i] at u
  exact .inr ⟨rfl,(threeRed r e (.inl (C.row p x).1) (.inr u)).1.symm.trans u⟩

/-- The colour of any quiet probe is detected by a fixed ordinary set. -/
theorem test (p : Quiet M b P) (x : Miss M P (C.rep i)) (j : Fin 3) :
    (∀ᶠ z in P, ¬ ∀ᶠ y in C.rep j, Red (M.L z y)) ↔ i = j := by
  constructor
  · intro e
    apply C.unique p x
    intro r
    obtain ⟨_,n,v⟩ := (e.and (read M P (C.rep j))).exists
    exact n (v.mono fun _ t ↦ t.symm ▸ r)
  rintro rfl
  apply (read M P (C.rep i)).mono
  intro z v r
  obtain ⟨_,e,t⟩ := (v.and r).exists
  exact x (e ▸ t)

end Palette

private theorem paletteOfOne (k : Blue b)
    (p : Quiet M b P) (q : Quiet M b Q) (r : Quiet M b R)
    (pq : first M P Q = 1) (qp : Red (first M Q P))
    (pr : Red (first M P R)) (rp : Red (first M R P))
    (qr : Red (first M Q R)) (rq : Red (first M R Q)) :
    Nonempty (Palette M b) := by
  have one : Red (first M P Q) := .inl pq
  obtain ⟨a,c⟩ := threeRed one (separate M P Q) pr qr
  have d := (threeRed qp (separate M Q P) qr pr).1
  have e := (threeRed rp (separate M R P) rq one).1
  have f := (threeRed rp (separate M R P) rq one).2
  rw [pq] at a c e
  rw [c] at d
  rw [← e] at f
  let s (i : Fin 3) := if i.val = 0 then P else if i.val = 1 then Q else R
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  refine ⟨k,s,?_,?_,?_⟩
  · intro i
    rcases cases3 i with rfl|rfl|rfl
    · exact p
    · exact q
    exact r
  · intro i
    rcases cases3 i with rfl|rfl|rfl
    · exact pq
    · exact a
    exact e.symm
  intro i
  rcases cases3 i with rfl|rfl|rfl
  · exact c
  · exact d.symm
  exact f

theorem quietPalette (k : Blue b)
    (p : Quiet M b P) (q : Quiet M b Q) (r : Quiet M b R)
    (a : Red (first M P Q)) (c : Red (first M Q R)) (d : Red (first M R P)) :
    Nonempty (Palette M b) := by
  have rev {U V} (u : Quiet M b U) (v : Quiet M b V) (e : Red (first M U V)) :=
    u.silent.incoming v.silent k u.far e (separate M U V)
  have x := rev p q a
  have y := rev q r c
  have z := rev r p d
  have t := (threeRed a (separate M P Q) z c).2
  rcases a with a|a
  · exact paletteOfOne k p q r a x z d c y
  rw [a] at t
  exact paletteOfOne k p r q t d (.inr a) x y c

open EndColumn.HighGraph in
theorem paletteOrCross [Nonempty X] (k : Blue b) : Nonempty (Palette M b) ∨
    ∃ H L, AtEnd M b H ∧ AtEnd M (7 - b) L ∧ Red (first M H L) := by
  refine or_iff_not_imp_right.mpr fun no ↦ ?_
  have p (A : Node M b) : Quiet M b (law A) :=
    ⟨lawAtEnd A,fun L l a ↦ no ⟨_,L,lawAtEnd A,l,a⟩⟩
  obtain ⟨A,B,C,x,y,z⟩ := Pentagon.threeContacts (M := M) k
  have hit {U V : Node M b} (e : Touch U V) : Red (first M (law U) (law V)) := by
    rw [lawLabel]
    exact (e.both k (p U).silent (p V).silent).1
  exact quietPalette k (p A) (p B) (p C) (hit x) (hit y) (hit z)

end RACatalog.S0N2.RA79.PairSamples
