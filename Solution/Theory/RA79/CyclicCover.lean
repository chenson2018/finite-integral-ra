/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SilentPairs

/-!
# A reciprocal triangle or an ordered hit at the opposite end

Three probes with red comparisons in all six orders automatically hit
every support at their own end. They give a genuine triangle over every
test. Failure of this configuration forces an ordered comparison across
the ends.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndColumn.HighGraph
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal UnsignedEnd
variable {X : Type*} {M : code.Rep X} {b : ℕ} {A B C K : Node M b}

structure Triple (A B C : Node M b) : Prop where
  ab : Both A B
  bc : Both B C
  ca : Both C A

theorem Triple.rotate (h : Triple A B C) : Triple B C A := ⟨h.bc,h.ca,h.ab⟩

private theorem shared (k : Blue b) (h : Triple A B C) (a : ¬ Hit A K)
    (d : ¬ Hit B K) (e : ¬ Hit C K) : K.val.support ≤ A.val.support := by
  intro x hit
  by_contra miss
  have r := (cycle h.ab.1 h.ca.2 h.bc.1).1
  have anySign {j} (s : Red j) (t : RedTargets A.val K.val b j) : False := by
    have ab : Red (A.val.L B.val) := h.ab.1
    rcases (show A.val.L B.val = j ∨ A.val.L C.val = j by unfold Red at ab s; omega) with u|u
    · exact d (t _ B.property u)
    exact e (t _ C.property u)
  have m := (values K.property A.val).resolve_left a
  exact (redTargetsOfDifference k A.property K.property m hit miss).elim
    (anySign (.inl rfl)) (anySign (.inr rfl))

/-- Sampling a member of this triple first suffices to hit any high target. -/
theorem Triple.covers (h : Triple A B C) (k : Blue b) (K : Node M b) :
    Hit A K ∨ Hit B K ∨ Hit C K := by
  by_contra! no
  have : Nonempty X := ⟨A.val.val ∅⟩
  obtain ⟨_,test⟩ := hitSupports M
  obtain ⟨x,_,s⟩ := test b k K.val K.property
  have a := shared k h no.1 no.2.1 no.2.2 x s
  have d := shared k h.rotate no.2.1 no.2.2 no.1 x s
  have e := shared k h.rotate.rotate no.2.2 no.1 no.2.1 x s
  have hit {P : Node M b} (hp : P.val.support x) : Red ((atPoint M x).L P.val) :=
    (tests P.val).hit.mpr (Eventually.of_forall fun _ ↦ hp)
  have u := (cycle (hit (P := A) a) (hit (P := B) d) h.ab.1).1
  have v := (cycle (hit (P := A) a) (hit (P := C) e) h.ca.2).1
  have w := (cycle (hit (P := B) d) (hit (P := C) e) h.bc.1).1
  have r := hit (P := B) d
  unfold Red at r
  omega

theorem Triple.realize (h : Triple A B C) (F : Finset X) :
    ∃ x y z, Extreme M F b x ∧ Extreme M F b y ∧ Extreme M F b z ∧
      Red (M.L x y) ∧ Red (M.L y z) ∧ Red (M.L z x) := by
  obtain ⟨i,f,u,v⟩ := ((A.property F).and ((labels A.val B.val).and
    (labels A.val C.val))).exists
  obtain ⟨j,g,z,w⟩ := ((B.property F).and (u.and (labels B.val C.val))).exists
  obtain ⟨l,t,q,p⟩ := ((C.property F).and (v.and w)).exists
  exact ⟨_,_,_,f,g,t,z.symm ▸ h.ab.1,p.symm ▸ h.bc.1,reverseRed M (q.symm ▸ h.ca.2)⟩

/-- The direction b is fixed in advance, including the end sampled first. -/
theorem tripleOrCross [Nonempty X] (k : Blue b) :
    (∃ A B C : Node M b, Triple A B C) ∨
    ∃ (P : Node M b) (L : Ultrafilter X), PairSamples.AtEnd M (7 - b) L ∧
      Red (PairSamples.first M (law P) L) := by
  refine or_iff_not_imp_right.mpr fun miss ↦ ?_
  have quiet (P : Node M b) : PairSamples.Silent M b (law P) :=
    fun L low red ↦ miss ⟨P,L,low,red⟩
  obtain ⟨A,B,C,a,d,e⟩ := Pentagon.threeContacts (M := M) k
  exact ⟨A,B,C,a.both k (quiet _) (quiet _),d.both k (quiet _) (quiet _),
    e.both k (quiet _) (quiet _)⟩

end RACatalog.S0N2.RA79.EndColumn.HighGraph
