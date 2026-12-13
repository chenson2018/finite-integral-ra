/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ReturnSigns

/-! # A triangle at one end forces a triangle at the other end -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {I J K P Q R : Vertex M} {b : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e) (fin : EndSetup M)

def TriangleAt (M : code.Rep X) (b : ℕ) :=
  ∃ I J K : Vertex M, I.EndAt b ∧ J.EndAt b ∧ K.EndAt b ∧ I.Adj J ∧ J.Adj K ∧ K.Adj I

namespace Diagram
variable (G : Diagram M)

include free fin in
theorem outgoing (blue : Blue b) (i : I.EndAt (7 - b)) :
    ∃ P, P.EndAt b ∧ I.Adj P ∧ G.arrow I P := by
  obtain ⟨P,Q,p,q,ip,iq,pq⟩ := pair free fin blue i
  by_cases h : G.arrow I P
  · exact ⟨_,p,ip,h⟩
  exact ⟨_,q,iq,by_contra fun n ↦ h ((G.cycSign ip iq pq).mpr n)⟩

include free fin in
/-- An arrow J → I and outgoing mixed arrows from J and I force
distinct target parts, by extending the mixed arrow out of I. -/
private theorem distinct (blue : Blue b) (i : I.EndAt (7 - b)) (j : J.EndAt (7 - b))
    (p : P.EndAt b) (q : Q.EndAt b) (ij : I.Adj J) (ip : I.Adj P) (jq : J.Adj Q)
    (e : G.arrow J I) (u : G.arrow I P) (v : G.arrow J Q) : P.Adj Q := by
  by_contra n
  have p' : P.EndAt (7 - (7 - b)) := by rwa [bd blue]
  obtain ⟨R,r,pr,ir⟩ := triangle free fin (br blue) p' i (ip.symm free)
  have s := G.cycSign ip ir pr
  have t := G.cycSign (ip.symm free) pr ir
  have zp := G.reverse ip
  have rj : ¬ R.Adj J := by
    intro h
    have l := G.cycSign ir ij h
    have w := G.reverse ij
    clear * - l s w u e
    tauto
  have z := G.alignment free fin blue j r q p jq (pr.symm free) rj n
  have h := G.reverse pr
  clear * - z v t zp h u
  tauto

include free fin in
theorem differentTargets (blue : Blue b) (i : I.EndAt (7 - b)) (j : J.EndAt (7 - b))
    (p : P.EndAt b) (q : Q.EndAt b) (ij : I.Adj J) (ip : I.Adj P) (jq : J.Adj Q)
    (u : G.arrow I P) (v : G.arrow J Q) : P.Adj Q := by
  by_cases e : G.arrow J I
  · exact G.distinct free fin blue i j p q ij ip jq e u v
  exact (G.distinct free fin blue j i q p (ij.symm free) jq ip
    ((G.reverse ij).mpr e) v u).symm free

end Diagram

include free fin in
theorem TriangleAt.other (blue : Blue b) (a : TriangleAt M (7 - b)) : TriangleAt M b := by
  obtain ⟨I,J,K,i,j,k,ij,jk,ki⟩ := a
  obtain ⟨G⟩ := diagram free I
  obtain ⟨P,p,ip,u⟩ := G.outgoing free fin blue i
  obtain ⟨Q,q,jq,v⟩ := G.outgoing free fin blue j
  obtain ⟨R,r,kr,w⟩ := G.outgoing free fin blue k
  exact ⟨P,Q,R,p,q,r,G.differentTargets free fin blue i j p q ij ip jq u v,
    G.differentTargets free fin blue j k q r jk jq kr v w,
    G.differentTargets free fin blue k i r p ki kr ip w u⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
