/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndParts
public import Solution.Theory.RA79.NoOpposed

/-! # Compatible directions on successive return middles -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C D U V : Vertex M} {b d : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e) (fin : EndSetup M)

/-- Points realizing A have an internal contact of sign d in B.
This fixes the sign to the next sufficiently accurate realization of B. -/
def Internal (A B : Vertex M) (d : ℕ) :=
  From M A.val (fun x ↦ Cell M A.val x ∧ B.val x ∧ ∃ p, B.val p ∧ M.L x p = d)

include free in
/-- Even when the edge lies on no triangle of limits, the two internal
directions cannot agree. -/
theorem Internal.opposed (a : A.Internal B d) (c : B.Internal A d) (r : Red d) : False := by
  have reduce {P Q : Vertex M} (f : P.Internal Q d) : P.Inside Q d := by
    intro E
    obtain ⟨x,o,h,t⟩ := f E
    exact ⟨x,o,h.2,t⟩
  exact Inside.opposed free (reduce a) (reduce c) r

include free in
/-- For a cover by P,Q,R and U touching both leaves, a triangle U,D,Q
forces an internal direction in the other leaf R. -/
theorem Diagram.forceInternal (G : Diagram M)
    (cover : ∀ x, A.val x ∨ B.val x ∨ C.val x)
    (ub : U.Adj B) (uc : U.Adj C) (du : D.Adj U) (db : D.Adj B) :
    Forces M U.val (fun x ↦ C.val x ∧
      ∃ p, C.val p ∧ M.L x p = G.label D U) := by
  classical
  obtain ⟨f,c,_,w⟩ := G.sample {D,B,U}
  rw [← w D (by simp) U (by simp)]
  obtain ⟨E,t⟩ := observe free (Set.toFinite ({B,C} : Set (Vertex M))) U
  have small := A.property.finiteExceptions
  let S := insert (f D) (insert (f B) (E ∪ small.toFinset))
  refine ⟨S,fun x o e ↦ ?_⟩
  have h := t x (fun m ↦ o (by simp [S,m])) (fun z m ↦ e z (by simp [S,m]))
  have ext : External M A.val x := by
    by_contra n
    exact o (by simp [S,n])
  have r := (G.red _ _).mp du
  have rb := (G.red _ _).mp db
  have bu := (G.red _ _).mp (ub.symm free)
  rw [← w D (by simp) U (by simp)] at r
  rw [← w D (by simp) B (by simp)] at rb
  rw [← w B (by simp) U (by simp)] at bu
  have dx := (e _ (by simp [S] : f D ∈ S)).mp ((c D (by simp) U (by simp)).mpr du)
  have bx := (e _ (by simp [S] : f B ∈ S)).mp
    ((c B (by simp) U (by simp)).mpr (ub.symm free))
  have same := (cyc rb rfl dx bx).1.trans
    (cyc rb rfl r bu).1.symm
  obtain ⟨p,ap,q⟩ := ext _ r
  have cp := (cover p).resolve_left ap
  have bp : ¬ B.val p := by
    intro l
    obtain ⟨d,rd,f⟩ := B.property.allFrom.block x ((h B (by simp)).mpr ub)
    have n := f p l
    have u := f _ ((c D (by simp) B (by simp)).mpr db)
    have z := rev r same
    unfold Red at rd r
    omega
  exact ⟨(h C (by simp)).mpr uc,p,cp.resolve_left bp,q⟩

include free in
theorem Diagram.internal (G : Diagram M)
    (cover : ∀ x, A.val x ∨ B.val x ∨ C.val x)
    (ub : U.Adj B) (uc : U.Adj C) (du : D.Adj U) (db : D.Adj B) :
    U.Inside C (G.label D U) := by
  exact (G.forceInternal free cover ub uc du db).fromLimit U.property

include free in
/-- Along an alternating triangle I,J,K, a point H at J's end
missing I and J sees the middle A of I,J. Its direction to A is
exactly the direction from I to J. -/
theorem Diagram.nextSign (G : Diagram M) {I J K H T : Vertex M}
    (blue : Blue b) (h : H.EndAt b)
    (a : Mid I J A b) (t : Mid J K T (7 - b)) (ki : K.Adj I)
    (hi : ¬ H.Adj I) (hj : ¬ H.Adj J) :
    H.Adj A ∧ (G.arrow H A ↔ G.arrow I J) := by
  have ha := a.covers free hi hj
  have ht := t.sameEnd free (br blue) (by rwa [bd blue] :
    H.EndAt (7 - (7 - b))) hj
  have aj := (a.disjoint free a).1
  have ak : ¬ A.Adj K := fun r ↦ a.misses free ki (t.left.symm free) (r.symm free)
  have at' := t.covers free aj ak
  have tj := t.right.symm free
  have jt := G.internal free (A := J) (B := K) (C := T) t.centre.cover
    t.left t.right a.left (ki.symm free)
  have th := G.internal free (A := I) (B := A) (C := J)
    (fun x ↦ by have := a.centre.cover x; tauto) (at'.symm free) tj ht ha
  have r := (G.red _ _).mp a.left
  have s := (G.red _ _).mp ht
  have n : G.label I J ≠ G.label H T :=
    fun eq ↦ Inside.opposed free jt (eq.symm ▸ th) r
  have u := G.cycSign ha ht at'
  refine ⟨ha,?_⟩
  unfold arrow at *
  unfold Red at r s
  omega

include free fin in
/-- Between any two fixed parts on opposite ends, all edges have
one direction. The edges need not share either endpoint. -/
theorem Diagram.alignment (G : Diagram M) {I J H : Vertex M}
    (blue : Blue b) (i : I.EndAt (7 - b)) (u : U.EndAt (7 - b))
    (j : J.EndAt b) (h : H.EndAt b) (ij : I.Adj J) (uh : U.Adj H)
    (ui : ¬ U.Adj I) (hj : ¬ H.Adj J) : G.arrow U H ↔ G.arrow I J := by
  by_cases hi : H.Adj I
  · have h' : H.EndAt (7 - (7 - b)) := by rwa [bd blue]
    have e := G.opposite free fin (br blue) h' u i (uh.symm free) hi ui
    have g := G.opposite free fin blue i h j (hi.symm free) ij hj
    exact (G.reverse uh).trans ((not_congr e).trans
      ((G.reverse (hi.symm free)).symm.trans g))
  have j' : J.EndAt (7 - (7 - b)) := by rwa [bd blue]
  obtain ⟨K,k,jk,ik⟩ := triangle free fin (br blue) j' i (ij.symm free)
  obtain ⟨A,a⟩ := middleAt free fin blue i j ij
  obtain ⟨T,t⟩ := middleAt free fin (br blue) j' k jk
  obtain ⟨ha,e⟩ := G.nextSign free blue h a t (ik.symm free) hi hj
  have ua := a.sameEnd free blue u ui
  have q := G.cycSign (uh.symm free) ha ua
  have r := G.reverse uh
  clear * - q r e
  tauto

end RACatalog.S0N2.RA79.PageCover.Vertex
