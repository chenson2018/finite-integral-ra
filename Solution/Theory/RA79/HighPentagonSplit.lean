/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HighPentagon
public import Solution.Theory.RA79.EndReturnColumn

/-! # The two signs at each vertex of a chordless pentagon -/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndColumn.HighGraph
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal UnsignedEnd
variable {X : Type*} {M : code.Rep X} {b : ℕ} {A B C D E : Node M b}

private theorem opposite (k : Blue b) (ab : Hit A B) (ac : Gap A C)
    (ad : Gap A D) (bc : Gap B C) (dc : Hit D C) :
    ∀ᶠ i in U X, CoversTail C.val (A.val.val i) (3 - A.val.L B.val) b := by
  obtain ⟨x,p,h⟩ := (((tests C.val).hit.mp dc).and ((tests A.val).observes D.val)).exists
  have miss := fun e ↦ rb (h.mp e) k ad.2
  apply ((A.property {D.val.val x}).and ((neg miss).and
    (((tests C.val).observes A.val).and (colLabels A.val B.val)))).mono
  rintro i ⟨f,m,r,e⟩
  have t := tailAbove k C.property p ((f _ (Finset.mem_singleton_self _)).resolve_left m)
    (fun u ↦ rb (r.mp u) k ac.1)
  have bad : ¬ CoversTail C.val (A.val.val i) (A.val.L B.val) b := fun v ↦
    rb ((coversTail_iff k ab).mp v _ B.property e) k bc.1
  rcases ab with d|d <;> rw [d] at bad ⊢
  · exact t.resolve_left bad
  exact t.resolve_right bad

theorem distinct (k : Blue b) (no : ¬ Three M b) (ab : Hit A B) (ae : Hit A E)
    (ac : Gap A C) (ad : Gap A D) (bd : Gap B D) (ec : Gap E C) (cd : Both C D) :
    A.val.L B.val ≠ A.val.L E.val := by
  intro eq
  obtain ⟨i,h,g⟩ := ((opposite k ab ad ac bd cd.1).and
    (opposite k ae ac ad ec cd.2)).exists
  rw [← eq] at g
  obtain ⟨K,f,r⟩ := extremeProbe (M := M) k (rr ab) (A.val.val i)
  have u : Hit ⟨K,f⟩ C := (coversTail_iff k (rr ab)).mp g K f r
  have v : Hit ⟨K,f⟩ D := (coversTail_iff k (rr ab)).mp h K f r
  exact no ⟨_,_,_,u.touch,cd.1.touch,v.touch.symm⟩

structure Ring (P : Fin 5 → Node M b) : Prop where
  step : ∀ i, Both (P i) (P (i+1))
  skip : ∀ i, Gap (P i) (P (i+2))
  apart : ∀ i, (P i).val.L (P (i+1)).val ≠ (P i).val.L (P (i+4)).val
  first : (P 0).val.L (P 1).val = 1

private theorem arrange (k : Blue b) (no : ¬ Three M b) (ab : Both A B) (bc : Both B C)
    (cd : Both C D) (de : Both D E) (ea : Both E A) (ac : Gap A C) (bd : Gap B D)
    (ce : Gap C E) (da : Gap D A) (eb : Gap E B) (one : A.val.L B.val = 1) :
    ∃ P : Fin 5 → Node M b, Ring P := by
  let P : Fin 5 → Node M b := fun i ↦
    if i = 0 then A else if i = 1 then B else if i = 2 then C else if i = 3 then D else E
  refine ⟨P,?_,?_,?_,one⟩
  · intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact ab
    · exact bc
    · exact cd
    · exact de
    exact ea
  · intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact ac
    · exact bd
    · exact ce
    · exact da
    exact eb
  intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact distinct k no ab.1 ea.2 ac da.symm bd ce.symm cd
  · exact distinct k no bc.1 ab.2 bd eb.symm ce da.symm de
  · exact distinct k no cd.1 bc.2 ce ac.symm da eb.symm ea
  · exact distinct k no de.1 cd.2 da bd.symm eb ac.symm ab
  exact distinct k no ea.1 de.2 eb ce.symm ac bd.symm bc

theorem ringOfNoThree [Nonempty X] (k : Blue b) (no : ¬ Three M b) :
    ∃ P : Fin 5 → Node M b, Ring P := by
  obtain ⟨A,B,C,D,E,ab,bc,cd,de,ea,ac,bd,ce,da,eb⟩ := (threeOrFive k).resolve_left no
  rcases ab.1 with h|h
  · exact arrange k no ab bc cd de ea ac bd ce da eb h
  have ne := distinct k no ab.1 ea.2 ac da.symm bd ce.symm cd
  exact arrange k no ea.symm de.symm cd.symm bc.symm ab.symm da.symm ce.symm bd.symm ac.symm
    eb.symm (ea.2.resolve_right (fun a ↦ ne (h.trans a.symm)))

end RACatalog.S0N2.RA79.EndColumn.HighGraph
