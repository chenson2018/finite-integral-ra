/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndTriangle
import Mathlib.Data.Finset.Max

/-! # Two parts at one end are impossible -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {I J K A P T Q : Vertex M} {b : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e) (fin : EndSetup M)

include free fin in
private theorem nonadj (blue : Blue b) (i : I.EndAt b) (j : J.EndAt b) (k : K.EndAt b)
    (u : ¬ I.Adj K) (v : ¬ J.Adj K) : ¬ I.Adj J :=
  independentOutside free fin (br blue) (by rwa [bd blue] : K.EndAt (7 - (7 - b)))
    (by rwa [bd blue] : I.EndAt (7 - (7 - b))) (by rwa [bd blue] : J.EndAt (7 - (7 - b))) u v

include free fin in
/-- If one end is bipartite, every vertex at the other end has a
neighbour in either prescribed part. -/
private theorem meetsPart (blue : Blue b) (no : ¬ TriangleAt M b)
    (i : I.EndAt (7 - b)) (j : J.EndAt b) : ∃ H, H.EndAt b ∧ I.Adj H ∧ ¬ H.Adj J := by
  obtain ⟨U,V,u,v,iu,iv,uv⟩ := pair free fin blue i
  by_cases h : U.Adj J
  · exact ⟨_,v,iv,fun g ↦ no ⟨_,_,_,u,v,j,uv,g,h.symm free⟩⟩
  exact ⟨_,u,iu,h⟩

include free fin in
private theorem minimal (blue : Blue b) (no : ¬ TriangleAt M b)
    (i : I.EndAt (7 - b)) (j : J.EndAt b) :
    ∃ U V : Vertex M, U.EndAt (7 - b) ∧ V.EndAt b ∧ U.Adj V ∧
      ∀ Q : Vertex M, Q.EndAt (7 - b) → ¬ Q.Adj U → ¬ Q.Adj V →
        ∃ H : Vertex M, H.EndAt b ∧ Q.Adj H ∧ ¬ H.Adj V ∧ ¬ H.Adj U := by
  classical
  have low := fin.finite _ (br blue)
  have high := fin.finite _ blue
  let S := low.toFinset.filter fun U : Vertex M ↦ U.EndAt (7 - b) ∧ ¬ U.Adj I
  let N (U : Vertex M) := high.toFinset.filter fun H ↦ H.EndAt b ∧ U.Adj H ∧ ¬ H.Adj J
  have si : I ∈ S := Finset.mem_filter.mpr ⟨low.mem_toFinset.mpr i,i,irreflexive free _⟩
  obtain ⟨U,m,g⟩ := S.exists_min_image (fun U ↦ (N U).card) ⟨_,si⟩
  obtain ⟨u,ui⟩ := (Finset.mem_filter.mp m).2
  obtain ⟨V,v,a,d⟩ := meetsPart free fin blue no u j
  refine ⟨U,V,u,v,a,fun Q q qu qv ↦ ?_⟩
  have qi := nonadj free fin (br blue) q i u qu (fun r ↦ ui (r.symm free))
  have bound := g Q (Finset.mem_filter.mpr ⟨low.mem_toFinset.mpr q,q,qi⟩)
  by_contra! fail
  have sub : N Q ⊂ N U := by
    constructor
    · intro H l
      obtain ⟨h,w,z⟩ := (Finset.mem_filter.mp l).2
      have hu := fail H h w (nonadj free fin blue h v j z d)
      exact Finset.mem_filter.mpr ⟨high.mem_toFinset.mpr h,h,hu.symm free,z⟩
    intro inc
    exact qv (Finset.mem_filter.mp (inc (show V ∈ N U from
      Finset.mem_filter.mpr ⟨high.mem_toFinset.mpr v,v,a,d⟩))).2.2.1
  exact (Nat.not_lt_of_le bound) (Finset.card_lt_card sub)

include free fin in
/-- Use two successive middles. The first has a neighbour at the
opposite end missing the second, hence outside the original part. -/
private theorem escape (blue : Blue b) (a : Mid I J A b)
    (t : Mid J K T (7 - b)) (ki : K.Adj I) :
    ∃ P, P.EndAt b ∧ A.Adj P ∧ P.Adj J := by
  have aj := (a.disjoint free a).1
  have ak : ¬ A.Adj K := fun r ↦ a.misses free ki (t.left.symm free) (r.symm free)
  obtain ⟨V,p,u,n⟩ := privateAt free fin blue (t.covers free aj ak)
  refine ⟨V,p,u,by_contra fun h ↦ n (Adj.symm (A := V) (B := T) free ?_)⟩
  exact t.sameEnd free (br blue) (by rw [bd blue]; exact p :
    V.EndAt (7 - (7 - b))) h

include free fin in
/-- If P in the other part sees the middle A, its low neighbours
cannot belong to I's part when I was chosen minimally. -/
private theorem avoidPart (blue : Blue b) (j : J.EndAt b)
    (p : P.EndAt b) (a : Mid I J A b)
    (ap : A.Adj P) (pj : P.Adj J)
    (minim : ∀ Q : Vertex M, Q.EndAt (7 - b) → ¬ Q.Adj I → ¬ Q.Adj J →
      ∃ H : Vertex M, H.EndAt b ∧ Q.Adj H ∧ ¬ H.Adj J ∧ ¬ H.Adj I)
    (q : Q.EndAt (7 - b)) (qi : ¬ Q.Adj I) (qp : Q.Adj P) : False := by
  obtain ⟨G⟩ := diagram free I
  have qa := a.sameEnd free blue q qi
  by_cases qj : Q.Adj J
  · have eq := G.transfer a qj qa (ap.symm free) qp qp pj
    have n := G.cycSign qp qj pj
    clear * - eq n
    tauto
  obtain ⟨H,h,qh,hj,hi⟩ := minim Q q qi qj
  have ha := a.covers free hi hj
  have ph : P.Adj H := by
    by_contra n
    exact nonadj free fin blue p j h n (fun e ↦ hj (e.symm free)) pj
  have eq := G.cycSign qp qa (ap.symm free)
  have r := G.cycSign qh qa ha
  have n := G.cycSign qp qh ph
  clear * - eq r n
  tauto

include free fin in
/-- Both ends must contain triangles. In particular the bound of three
parts in the graph of limits is attained. -/
theorem threeParts [Nonempty X] (blue : Blue b) : TriangleAt M b := by
  by_contra no
  have other : ¬ TriangleAt M (7 - b) := fun h ↦ no (h.other free fin blue)
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y,e,_⟩ := extreme M (.inl rfl) blue x ∅
  have r : Red (M.L x y) := .inl e
  obtain ⟨S,s,_⟩ := privateEnd r (br blue)
  obtain ⟨U,u,_⟩ := privateEnd r blue
  obtain ⟨I,J,i,j,ij,m⟩ := minimal (I := ⟨S,s.limit⟩) (J := ⟨U,u.limit⟩) free fin blue no s u
  have j' : J.EndAt (7 - (7 - b)) := by rwa [bd blue]
  obtain ⟨K,k,jk,ik⟩ := triangle free fin (br blue) j' i (ij.symm free)
  obtain ⟨A,a⟩ := middleAt free fin blue i j ij
  obtain ⟨T,t⟩ := middleAt free fin (br blue) j' k jk
  obtain ⟨P,p,ap,pj⟩ := escape free fin blue a t (ik.symm free)
  have p' : P.EndAt (7 - (7 - b)) := by rwa [bd blue]
  obtain ⟨Q,q,pq,qi⟩ := meetsPart free fin (br blue) other p' i
  exact avoidPart free fin blue j p a ap pj m q qi (pq.symm free)

end RACatalog.S0N2.RA79.PageCover.Vertex
