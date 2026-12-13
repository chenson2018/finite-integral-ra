/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathLocal

/-!
# Rules for sampling across the bipartite graph

A missing edge is visible in both orders. For a conditional comparison
whose sign differs from the ordered sign, even its prescribed return
middle separates the two ends.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H K L W : Ultrafilter X}

theorem orderedSeparator (k : Blue b) (h : AtEnd M b H) (l : AtEnd M (7 - b) L)
    (r : Red (first M H L)) : ∃ W, Separates M H L W b := by
  obtain ⟨W,w,u,v⟩ := jointSeparation M k H L h l ⟨_,r,separate M H L⟩
  exact ⟨W,h,l,w,u,v⟩

theorem missReverse (k : Blue b) (h : AtEnd M b H) (l : AtEnd M (7 - b) L)
    (a : first M H L = 7 - b) : first M L H = b := by
  apply (h.colour L).resolve_left
  intro r
  have f := (ReciprocityTests.checked M).reciprocal k h l
    (JointRed.symm ⟨_,r,separate M L H⟩)
  exact rb f.1 (br k) a

theorem missReverseBack (k : Blue b) (h : AtEnd M b H) (l : AtEnd M (7 - b) L)
    (a : first M L H = b) : first M H L = 7 - b :=
  missReverse (br k) l (by rwa [bd k]) (a.trans (bd k).symm)

theorem BlueSides.oppositeLeft (u : BlueSides M H L W b) (k : Blue b) (r : Red d)
    (f : first M H L = d) (g : first M L H = 3 - d)
    (j : Joint M H L (3 - d)) : first M H W = b := by
  rcases u.left k (f.symm ▸ r) with e|e
  · exact e
  rw [f] at e
  rcases (u.swap k).left (br k) (g.symm ▸ rr r) with m|m
  · exact (u.localConflict k r f g e m j).elim
  rw [g,rd r] at m
  have c := j.after W
  rw [e,m] at c
  have := (red_cycle (rr r) r (rr r) c).1
  unfold Red at r
  omega

theorem BlueSides.ambiguous (u : BlueSides M H L W b) (k : Blue b) (r : Red d)
    (f : first M H L = d) (j : Joint M H L (3 - d)) : Separates M H L W b := by
  by_cases g : first M L H = d
  · exact u.equal k r f g
  have s := (ReciprocityTests.checked M).reverseHit k u.hi u.lo (f.symm ▸ r)
  have a : first M L H = 3 - d := by unfold Red at r s; omega
  have p := j.revRed (rr r)
  rw [rd r] at p
  refine ⟨u.hi,u.lo,u.free k,u.oppositeLeft k r f a j,?_⟩
  exact (u.swap k).oppositeLeft (br k) (rr r) a (by rwa [rd r]) (by rwa [rd r])

theorem Mixed.mismatch (m : Mixed M H L W b d) (k : Blue b) (r : Red d)
    (h : AtEnd M b H) (f : first M H L = 3 - d) : Separates M H L W b := by
  have u : BlueSides M H L W b := ⟨h,m.lo,m.hw,m.wl⟩
  exact u.ambiguous k (rr r) f (by rw [rd r]; exact m.hl)

theorem JointRed.separation (j : JointRed M H L) (k : Blue b)
    (h : AtEnd M b H) (l : AtEnd M (7 - b) L) : ∃ W, Separates M H L W b := by
  obtain ⟨W,m,p,q⟩ := jointSeparation M k H L h l j
  exact ⟨W,h,l,m,p,q⟩

theorem JointRed.redFirst (j : JointRed M H L) (k : Blue b)
    (h : AtEnd M b H) (l : AtEnd M (7 - b) L) : Red (first M H L) :=
  ((ReciprocityTests.checked M).reciprocal k h l j).1

theorem Mixed.hitAtEnd (m : Mixed M H L W b d) (k : Blue b) (r : Red d)
    (h : AtEnd M b H) : first M H L ≠ 7 - b :=
  rb (JointRed.redFirst ⟨_,r,m.hl⟩ k h m.lo) (br k)

theorem Mixed.mismatchMarks (m : Mixed M H L W b d) (k : Blue b) (r : Red d)
    (h : AtEnd M b H) (f : first M H L = 3 - d) :
    first M H W = b ∧ first M L W = 7 - b :=
  ⟨(m.mismatch k r h f).left,(m.mismatch k r h f).right⟩

namespace PathTests

theorem missing (l : AtEnd M b L) (n : ¬ JointRed M H L) : first M H L = b :=
  (l.colour H).resolve_left fun r ↦ n ⟨_,r,separate M H L⟩

theorem included (k : Blue b) (h : AtEnd M b K) (l : AtEnd M (7 - b) L)
    (i : neighbours M b H ⊆ neighbours M b K)
    (x : first M H L ≠ 7 - b) (y : first M K L = 7 - b) : False :=
  rb ((i ⟨l,_,(l.colour H).resolve_right x,separate M H L⟩).2.redFirst k h l) (br k) y

theorem fan {P : Ultrafilter X} (k : Blue b)
    (h : AtEnd M b H) (a : AtEnd M b K) (c : AtEnd M b P) (l : AtEnd M (7 - b) L)
    (i : neighbours M b K ∩ neighbours M b P ⊆ neighbours M b H)
    (x : first M L H = b) (y : first M L K ≠ b) (z : first M L P ≠ b) : False := by
  have e : JointRed M L K := ⟨_,(a.colour L).resolve_right y,separate M L K⟩
  have f : JointRed M L P := ⟨_,(c.colour L).resolve_right z,separate M L P⟩
  have j := (i ⟨⟨l,e.symm⟩,⟨l,f.symm⟩⟩).2
  exact rb (j.redFirst k h l) (br k) (missReverseBack k h l x)

theorem part1 {p q r : Prop} (a : p → q ∧ r) (x : p) (y : ¬ q) : False :=
  y (a x).1

theorem part2 {p q r : Prop} (a : p → q ∧ r) (x : p) (y : ¬ r) : False :=
  y (a x).2

end PathTests
end RACatalog.S0N2.RA79.PairSamples
