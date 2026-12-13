/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Signed
public import Solution.Theory.RA79.FourEnds

/-! # A restriction on centres at one finite end -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A I J R Q : Vertex M} {b d : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
/-- The missing red edge can be completed to a path of either sign,
while retaining any prescribed finite tests at its endpoints. -/
theorem Mid.holePath (m : Mid I J A b) (r : Red d) (F : Finset X) :
    ∃ l a z, l ∉ F ∧ (∀ x ∈ F, I.val x ↔ Red (M.L x l)) ∧
      a ∉ F ∧ (∀ x ∈ F, A.val x ↔ Red (M.L x a)) ∧ M.L a z = d ∧ M.L z l = d := by
  classical
  obtain ⟨E,u⟩ := I.property.contactTest free A.property
  obtain ⟨T,v⟩ := A.property.contactTest free A.property
  obtain ⟨l,lo,a,ao,no,h,k⟩ := m.holes (F ∪ E ∪ T)
  have al := (u l (fun w ↦ lo (by simp [w])) (fun x w ↦ h x (by simp [w]))).mpr m.right
  have ne : a ≠ l := by
    rintro rfl
    exact irreflexive free A ((v _ (fun w ↦ ao (by simp [w]))
      (fun x w ↦ k x (by simp [w]))).mp al)
  obtain ⟨z,az,zl⟩ := redPath M r ne (fun e ↦ no (reverseRed M (e.symm ▸ r)))
  exact ⟨l,a,z,fun w ↦ lo (by simp [w]),fun x w ↦ h x (by simp [w]),
    fun w ↦ ao (by simp [w]),fun x w ↦ k x (by simp [w]),az,zl⟩

include free in
/-- A red path through a hole gives an internal contact in a
non-neighbour of the centre, with either prescribed sign. -/
theorem Mid.insideAtFinite (m : Mid I J A b) (blue : Blue b)
    (small : Set.Finite {W : Vertex M | W.EndAt (7 - b)}) (r : Red d) :
    ∃ R : Vertex M, R.EndAt (7 - b) ∧ ¬ I.Adj R ∧ A.Inside R d := by
  classical
  let L := {R : Vertex M | R.EndAt (7 - b) ∧ ¬ I.Adj R}
  have s : L.Finite := small.subset fun _ h ↦ h.1
  let := s.fintype
  by_contra! bad
  choose F fail using fun w : ↥L ↦ not_forall.mp (bad w.val w.property.1 w.property.2)
  obtain ⟨T,u⟩ := observe free small I
  obtain ⟨E,v⟩ := observe free small A
  obtain ⟨l,a,z,lo,h,ao,k,az,zl⟩ := m.holePath free r (T ∪ E ∪ Finset.univ.biUnion F)
  obtain ⟨R,p,rz,t⟩ := signedEnd (M := M) (br blue) z (rr r)
  obtain ⟨x,_,xz,w⟩ := t {l}
  have dx := (rev (rr r) xz).trans (rd r)
  have miss : ¬ I.Adj R := fun e ↦ comparable M r zl dx ((w l (by simp)).mp
    ((u l (fun w ↦ lo (by simp [w])) (fun x w ↦ h x (by simp [w])) R p).mpr e))
  have ra := m.sameEnd free blue p (fun z ↦ miss (z.symm free))
  have ar := (v a (fun w ↦ ao (by simp [w])) (fun x w ↦ k x (by simp [w])) R p).mpr
    (ra.symm free)
  let y : ↥L := ⟨R,p,miss⟩
  have sub : F y ⊆ T ∪ E ∪ Finset.univ.biUnion F := fun _ w ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y,Finset.mem_univ _,w⟩)
  exact fail y ⟨a,fun w ↦ ao (sub w),⟨ar,z,rz,az⟩,fun x w ↦ k x (sub w)⟩

include free in
/-- In the direction of the centred edge the non-neighbour also
misses the leaf. No finiteness is needed at the leaf's end. -/
theorem Mid.finiteCentre (m : Mid I J A b) (G : Diagram M) (blue : Blue b)
    (small : Set.Finite {W : Vertex M | W.EndAt (7 - b)})
    (i : I.EndAt (7 - b)) (j : J.EndAt b) :
    ∃ R : Vertex M, R.EndAt (7 - b) ∧ ¬ I.Adj R ∧ ¬ R.Adj J ∧ A.Inside R (G.label I J) := by
  have red := (G.red _ _).mp m.left
  obtain ⟨R,r,ir,ar⟩ := m.insideAtFinite free blue small red
  refine ⟨R,r,ir,?_,ar⟩
  intro u
  obtain ⟨D,rd,jd,_⟩ := mixedTriangle free blue r j u
  have j' : J.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have link := G.fullLink free (br blue) j' i r (m.left.symm free) (u.symm free)
  have same : G.arrow J I ↔ G.arrow J R := by
    by_contra n
    exact ir (link.mpr n)
  have x := (G.reverse m.left).trans ((not_congr same).trans (G.reverse u).symm)
  have y := G.cycSign u rd jd
  have eq := G.labels m.left (rd.symm free) (x.trans (y.trans (G.reverse (rd.symm free)).symm))
  have a := G.internal free m.centre.cover u (ar.adjacent.symm free) (rd.symm free) (jd.symm free)
  rw [← eq] at a
  exact Inside.opposed free ar a red

include free in
/-- A contact with the same direction at the new vertex must
also meet the centre or the leaf. -/
theorem Mid.finiteCentreContact (m : Mid I J A b) (G : Diagram M)
    (ar : A.Inside R (G.label I J)) (rq : R.Adj Q)
    (same : G.label R Q = G.label I J) : Q.Adj I ∨ Q.Adj J := by
  by_contra! n
  have qa := m.covers free n.1 n.2
  have h := (G.forceEdge free (ar.adjacent.symm free) qa rq).fromLimit R.property
  rw [same] at h
  exact Inside.opposed free ar h ((G.red _ _).mp m.left)

end RACatalog.S0N2.RA79.PageCover.Vertex
