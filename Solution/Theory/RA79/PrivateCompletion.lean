/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MinimalRow
public import Solution.Theory.RA79.ExtremeInternal

/-! # A private low neighbour of the third point of a triangle -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {U J A : Vertex M} {d : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e) (fin : EndSetup M)

include free in
/-- If the neighbours at one end of A consist of one whole part, each sign
occurs internally in some such neighbour at points realizing A. -/
theorem insideClass {b : ℕ} (blue : Blue b)
    (small : Set.Finite {I : Vertex M | I.EndAt b})
    (closed : ∀ Q W : Vertex M, Q.EndAt b → W.EndAt b → ¬ W.Adj Q → ¬ Q.Adj U → ¬ W.Adj U)
    (part : ∀ W : Vertex M, W.EndAt b → (W.Adj A ↔ ¬ W.Adj U)) (r : Red d) :
    ∃ W : Vertex M, W.EndAt b ∧ W.Adj A ∧ A.Inside W d := by
  classical
  let L := {W : Vertex M | W.EndAt b ∧ W.Adj A}
  have l : L.Finite := small.subset fun _ h ↦ h.1
  let := l.fintype
  by_contra! bad
  choose F avoid using fun w : ↥L ↦ not_forall.mp (bad w.val w.property.1 w.property.2)
  obtain ⟨a,o,c,e⟩ := (observe free small A).fromLimit A.property (Finset.univ.biUnion F)
  obtain ⟨Q,q,qa,f⟩ := signedEnd (M := M) blue a r
  have qu := (part Q q).mp (((c Q q).mp qa).symm free)
  obtain ⟨G,g⟩ := observe free small Q
  obtain ⟨x,out,xa,v⟩ := f G
  obtain ⟨t,h,k⟩ := Deletion.complete r xa
  have tx : Red (M.L t x) := k.symm ▸ r
  obtain ⟨P,p,pt,px⟩ := privateEnd tx blue
  let W : Vertex M := ⟨P,p.limit⟩
  have wq : ¬ W.Adj Q := fun z ↦ px ((g x out v W p).mpr (z.symm free))
  have wu : ¬ W.Adj U := closed Q W q p wq qu
  have wa := (part W p).mpr wu
  let w : ↥L := ⟨W,p,wa⟩
  have sub : F w ⊆ Finset.univ.biUnion F := fun _ m ↦
    Finset.mem_biUnion.mpr ⟨w,Finset.mem_univ _,m⟩
  exact avoid w ⟨a,fun m ↦ o (sub m),⟨(c W p).mpr (wa.symm free),t,pt,h⟩,fun y m ↦ e y (sub m)⟩

include free fin in
/-- If the low neighbours of A consist of one whole part, each sign
occurs internally in some low neighbour at points realizing A. -/
theorem insidePart (u : U.EndAt 4)
    (part : ∀ W : Vertex M, W.EndAt 4 → (W.Adj A ↔ ¬ W.Adj U)) (r : Red d) :
    ∃ W : Vertex M, W.EndAt 4 ∧ W.Adj A ∧ A.Inside W d := by
  apply insideClass free (.inr rfl) (fin.finite _ (.inr rfl)) _ part r
  exact fun _ _ q p wq qu ↦ independentOutside free fin (show Blue 3 from .inl rfl)
    q p u wq (fun z ↦ qu (z.symm free))

include free fin in
/-- The entire source part sees the middle. If these were all its low
neighbours, a private completion would oppose the forced direction. -/
theorem Mid.escape (m : Mid U J A 3) (u : U.EndAt 4) (j : J.EndAt 3)
    (minim : ∀ Q : Vertex M, Q.EndAt 4 → ¬ Q.Adj U → ¬ Q.Adj J →
      ∃ H : Vertex M, H.EndAt 3 ∧ Q.Adj H ∧ ¬ H.Adj J ∧ ¬ H.Adj U) :
    ∃ W : Vertex M, W.EndAt 4 ∧ W.Adj A ∧ W.Adj U := by
  by_contra! no
  obtain ⟨G⟩ := diagram free U
  have part (W : Vertex M) (w : W.EndAt 4) : W.Adj A ↔ ¬ W.Adj U :=
    ⟨no W w,m.sameEnd free (.inl rfl) w⟩
  have r := (G.red _ _).mp m.left
  obtain ⟨W,w,wa,f⟩ := insidePart free fin u part r
  have t := G.forceRow free fin u j m minim w (no W w wa)
  exact Inside.opposed free f (t.fromLimit W.property) r

end RACatalog.S0N2.RA79.PageCover.Vertex
