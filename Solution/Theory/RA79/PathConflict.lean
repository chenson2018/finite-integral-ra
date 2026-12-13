/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HolePath

/-! # A path obstruction for two middles in the six-cycle -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B H I J P Q : Vertex M} {b d : ℕ}
  {G : Diagram M} {s : Prop}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})

include free in
private theorem Arc.backLabel (ij : Arc G s I J) (pq : Arc G s P Q) :
    G.label Q P = 3 - G.label I J := by
  have r := (G.red _ _).mp ij.edge
  have t := (G.red _ _).mp (pq.edge.symm free)
  have e := pq.reverse.trans (not_congr ij.sign).symm
  unfold Diagram.arrow at e
  unfold Red at r t
  omega

private theorem InternalAt.excludes {l z : X} (h : A.InternalAt d l) (r : Red d)
    (zl : M.L z l = d) : ¬ A.val z := by
  intro az
  have e := rev r zl
  have f := h.sign r az (e.symm ▸ rr r)
  omega

private theorem leafConflict {l z : X} (r : Red d) (zl : M.L z l = d)
    (jl : J.val l) (jz : J.val z) (pz : P.val z)
    (force : Forces M J.val (P.InternalAt (3 - d))) : False := by
  classical
  obtain ⟨y,_,py,test⟩ := force.fromLimit J.property {l,z}
  have ly := (test l (by simp)).mp jl
  have zy := (test z (by simp)).mp jz
  have v := (cyc r zl zy ly).1
  have w := py.sign (rr r) pz (reverseRed M zy)
  have e := rev (rr r) v
  omega

include free finite in
/-- The two covers force a point on a red path into both leaves.
Its sign at a realization of the first leaf violates the second leaf's block. -/
theorem Mid.pathConflict (m : Mid I J A b) (t : Mid Q P B b) (blue : Blue b)
    (i : I.EndAt (7 - b)) (j : J.EndAt b) (qa : Q.Adj A) (ib : I.Adj B)
    (hb : H.Adj B) (ij : Arc G s I J) (ih : Arc G s I H) (qj : Arc G s Q J)
    (pq : Arc G s P Q) (jp : J.Adj P) : False := by
  classical
  obtain ⟨D,_,id,jd⟩ := (triangleAtBoth free finite blue i j ij.edge).1
  have di := ij.prev free (id.symm free) (jd.symm free)
  have r := (G.red _ _).mp ij.edge
  have ia : Forces M I.val (A.InternalAt (G.label I J)) := by
    rw [← G.labels di.edge ij.edge (di.sign.trans ij.sign.symm)]
    exact G.forceInternal free m.centre.cover ij.edge m.right di.edge (jd.symm free)
  have qa' : Forces M Q.val (A.InternalAt (G.label I J)) := by
    rw [← G.labels pq.edge ij.edge (pq.sign.trans ij.sign.symm)]
    exact G.forceInternal free m.centre.cover qj.edge qa pq.edge (jp.symm free)
  have ib' : Forces M I.val (B.InternalAt (G.label I J)) := by
    rw [← G.labels ih.edge ij.edge (ih.sign.trans ij.sign.symm)]
    exact G.forceEdge free ib hb ih.edge
  have ij' : Forces M I.val J.val :=
    From.reciprocal free (ij.edge.symm free) (fun _ h ↦ h)
  have jp' : Forces M J.val (P.InternalAt (3 - G.label I J)) := by
    rw [← ij.backLabel free qj]
    exact G.forceEdge free jp t.left (qj.edge.symm free)
  have avoid {U : Vertex M} (ua : U.Adj A)
      (f : Forces M U.val (A.InternalAt (G.label I J))) :
      Forces M A.val (fun a ↦ U.val a ∧ ¬ U.InternalAt (G.label I J) a) := by
    have no : ¬ A.Inside U (G.label I J) :=
      fun e ↦ Inside.opposed free (f.fromLimit U.property) e r
    exact (From.reciprocal free ua (fun _ h ↦ h)).both (forcesNotOfNotFrom no)
  obtain ⟨F,f⟩ := ia.both (ib'.both ij')
  obtain ⟨E,e⟩ := (avoid m.right ia).both (avoid qa qa')
  obtain ⟨l,a,z,o,u,n,v,az,zl⟩ := m.holePath free r (F ∪ E)
  obtain ⟨al,bl,jl⟩ := f l (fun h ↦ o (by simp [h])) (fun x h ↦ u x (by simp [h]))
  obtain ⟨⟨ai,ni⟩,aq,nq⟩ := e a (fun h ↦ n (by simp [h])) (fun x h ↦ v x (by simp [h]))
  have jz := ((m.centre.cover z).resolve_left (fun h ↦ ni ⟨ai,z,h,az⟩)).resolve_right
    (al.excludes r zl)
  have pz := ((t.centre.cover z).resolve_left (fun h ↦ nq ⟨aq,z,h,az⟩)).resolve_right
    (bl.excludes r zl)
  exact leafConflict r zl jl jz pz jp'

end RACatalog.S0N2.RA79.PageCover.Vertex
