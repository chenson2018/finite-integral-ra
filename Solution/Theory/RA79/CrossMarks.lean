/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossClasses

/-!
# Opposite marks and signs of joint comparisons

These facts use joint separation for mixed pairs. In particular,
the signs of the two ordered comparisons are not assumed to be
converses when both are red.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d e f : ℕ} {H K L P Q S : Ultrafilter X}

theorem red_cycle (r : Red d) (s : Red e) (t : Red f) (u : code.cyc d e f = true) :
    d = e ∧ f = 3 - d := by
  rcases r with rfl|rfl <;> rcases s with rfl|rfl <;> rcases t with rfl|rfl <;>
    first | contradiction | decide

theorem opposite_marks (k : Blue b) (q : AtEnd M b Q)
    (p : first M P S = 7 - b) (t : first M Q S = b) : Red (first M P Q) := by
  apply (q.colour P).resolve_right
  intro h
  have c := (separate M P Q).after S
  rw [p,t,h] at c
  rcases k with rfl|rfl <;> contradiction

theorem mark_cases (M : code.Rep X) (P : Ultrafilter X) (k : Blue b) (s : Escapes S) :
    Red (first M P S) ∨ first M P S = b ∨ first M P S = 7 - b := by
  have a := rangeFirst s M P
  unfold Blue at k
  unfold Red
  omega

theorem JointRed.all [Nonempty X] (k : Blue b) (sep : JointSeparation M b)
    (h : AtEnd M b H) (l : AtEnd M (7 - b) L) (a : JointRed M H L) (j : Joint M H L d) :
    Red d := by
  obtain ⟨W,_,u,v⟩ := sep H L h l a
  obtain ⟨A,m,B,n,r⟩ := eventually_prod_iff.mp (redRectangle k h l u v)
  obtain ⟨D,rfl,rfl,q⟩ := j
  obtain ⟨_,eq,x,y⟩ := (q.and ((pull m).and (pull n))).exists
  exact eq ▸ r x y

theorem JointRed.ordered [Nonempty X] (k : Blue b) (sep : JointSeparation M b)
    (h : AtEnd M b H) (l : AtEnd M (7 - b) L) (a : JointRed M H L) :
    Red (first M H L) := a.all k sep h l (separate M H L)

theorem at_mark (k : Blue b) (h : AtEnd M b H)
    (a : first M H S = b) (r : Red (first M P S)) :
    ∃ D, D ∈ neighbours M b P ∧ first M D S = b := by
  have other := upperBound (br k) (M := M) (L := H) (by rwa [bd k])
    (show Joint M S H (7 - b) by
      have j := (separate M H S).reverse
      rwa [a,show code.conv b = 7 - b by rcases k with rfl|rfl <;> decide] at j)
  obtain ⟨D,W,m⟩ := mixed (M := M) P k r
  exact ⟨D,⟨m.lo,_,r,m.hl⟩,m.below S other rfl⟩

end RACatalog.S0N2.RA79.PairSamples
