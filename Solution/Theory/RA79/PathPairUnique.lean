/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CheckedCases
public import Solution.Theory.RA79.PathPair55
public import Solution.Theory.RA79.PathPair551
public import Solution.Theory.RA79.PathPair66
public import Solution.Theory.RA79.PathPair66R

/-!
# At most one component larger than a single edge

The remaining pairs of paths are tested with the ordinary profiles on all
vertices. A five-vertex path can be reversed to choose its internal sign.
On six vertices we orient by side and retain both relative signs.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {c d : Part M b}

private theorem alignFive {q : ℕ → Node M b} {i : ℕ}
    (a : PathOrder c 5 false q) (k : Blue b) (no : ¬ HasSix M b) (r : Red i) :
    ∃ z, PathOrder c 5 false z ∧ side (z 0) = side (q 0) ∧
      Fixed (z 1) (z 2) i ∧ Fixed (z 2) (z 3) i := by
  obtain ⟨s,_,rs,_,_,f,g,_⟩ := a.signs k no (by decide)
  by_cases h : s = i
  · subst s
    exact ⟨q,a,rfl,f,g⟩
  have h' : 3 - s = i := by unfold Red at r rs; omega
  have sideEnd : side (q 4) = side (q 0) := a.main.parity k (i := 4) (by decide)
  rw [← h']
  exact ⟨_,a.reverse,sideEnd,g.flip rs,f.flip rs⟩

private theorem orientedSingle (k : Blue b) (no : ¬ HasSix M b) (s : Single c)
    {z : ℕ} (blue : Blue z) : ∃ p, PathOrder c 2 false p ∧ side (p 0) = z := by
  obtain ⟨m,e,w,G⟩ := component_order k no c
  obtain rfl := (G.single k no).mp s
  have sz := (G.size k no).2 s
  cases e
  · exact G.orient k blue (by decide)
  contradiction

variable [Nonempty X]

theorem large_unique (k : Blue b) (u : ¬ Single c) (v : ¬ Single d) : c = d := by
  have no := no_six M k
  by_contra cd
  rcases pair_cases k cd u v with ⟨p,q,A,B,sideQ,rest⟩ | ⟨p,q,A,B,all⟩
  · obtain ⟨i,_,r,_,_,f,g,_⟩ := A.signs k no (by decide)
    obtain ⟨z,Z,sideZ,h,j⟩ := alignFive B k no r
    by_cases ext : ∃ t : Part M b, t ≠ c ∧ t ≠ d
    · obtain ⟨t,tc,td⟩ := ext
      obtain ⟨w,W,sideW⟩ := orientedSingle k no (rest t tc td).1 (side_blue k (p 0))
      have layout := PairLayout.assemble (n := 12) (r := w) k no cd A Z
        (sideZ.trans sideQ) (.inr rfl) (fun _ ↦ ⟨t,W,tc.symm,td.symm,sideW⟩) (by
          intro y
          by_cases yc : y = c
          · exact .inl yc
          by_cases yd : y = d
          · exact .inr (.inl yd)
          exact .inr (.inr ⟨by decide,((rest t tc td).2 y yc yd).trans W.start.symm⟩))
      exact ShortCell.pair551 k layout r f g h j
    have layout := PairLayout.assemble (n := 10) (r := p) k no cd A Z
      (sideZ.trans sideQ) (.inl rfl) (by intro; omega) (by
        intro y
        by_cases yc : y = c
        · exact .inl yc
        exact .inr (.inl (Classical.byContradiction fun yd ↦ ext ⟨y,yc,yd⟩)))
    exact ShortCell.pair55 k layout r f g h j
  obtain ⟨z,Z,sideZ⟩ := B.orient k (side_blue k (p 0)) (by decide)
  have layout := PairLayout.assemble (n := 12) (r := p) k no cd A Z sideZ
    (.inl rfl) (by intro; omega) (fun x ↦ (all x).imp_right Or.inl)
  obtain ⟨i,_,r,_,t,f,g,_,h⟩ := A.signs k no (by decide)
  obtain ⟨j,_,s,_,w,a,e,_,l⟩ := Z.signs k no (by decide)
  rw [← t (by decide)] at h
  rw [← w (by decide)] at l
  by_cases eq : j = i
  · subst j
    exact ShortCell.pair66 k layout r f g h a e l
  have ne : j = 3 - i := by unfold Red at r s; omega
  rw [ne] at a e l
  exact ShortCell.pair66R k layout r f g h a e l

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
