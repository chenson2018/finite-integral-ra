/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndOpen

/-! # Signs at a single centre of a return under end agreement -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex.EndDiagram
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C H : Vertex M} {b : ℕ}

/-- A single centred return determines the sign at every nonadjacent
leaf when both edges belong to triangles of ends. -/
theorem singleCentre (G : EndDiagram M) (all : EndReflection M) (m : Mid A B C b)
    (blue : Blue b) (a : A.EndAt (7 - b)) (l : B.EndAt b) (h : H.EndAt b)
    (ah : A.Adj H) (bh : ¬ B.Adj H)
    (abTri : ∃ D : Vertex M, D.IsEnd ∧ A.Adj D ∧ B.Adj D)
    (ahTri : ∃ K : Vertex M, K.IsEnd ∧ A.Adj K ∧ H.Adj K) :
    G.arrow A B ↔ G.arrow A H := by
  classical
  obtain ⟨D,d,ad,bd⟩ := abTri
  obtain ⟨K,k,ak,hk⟩ := ahTri
  have ea := a.isEnd (br blue)
  have eb := l.isEnd blue
  have eh := h.isEnd blue
  let S : Finset (Vertex M) := {A,B,H,D,K}
  have ends : ∀ i ∈ S, IsEnd i := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    rintro i (rfl|rfl|rfl|rfl|rfl) <;> assumption
  obtain ⟨f,c,_,w⟩ := G.sample S ends
  have ca : C.Adj A := by
    intro F
    obtain ⟨x,o,u,t⟩ := m.centre.right F
    exact ⟨x,o,u.1,t⟩
  have force := (From.forceEnd ca all (br blue)).pair
    ((From.forceEnd (m.left.endSymm all ea eb) all (br blue)).pair
      (From.forceEnd (ah.endSymm all ea eh) all (br blue)))
  have s := A.property.finiteExceptions
  obtain ⟨x,o,⟨cx,bx,hx⟩,test,_⟩ := force.sample a (S.image f ∪ s.toFinset)
  have ext : External M A.val x := by
    by_contra bad
    exact o (Finset.mem_union_right _ (s.mem_toFinset.mpr bad))
  obtain ⟨p,np,bp,r,avoid⟩ := m.splitExternal bx cx ext
  have hit (V : Vertex M) (v : V ∈ S) (av : A.Adj V) : Red (M.L (f V) x) :=
    (test _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f v))).mp
      ((c V v A (by simp [S])).mpr (av.endSymm all ea (ends V v)))
  have sign (U V : Vertex M) (u : U ∈ S) (v : V ∈ S) (au : A.Adj U)
      (av : A.Adj V) (uv : U.Adj V) : M.L x (f V) = 3 - G.label A U := by
    have e := (cyc ((G.red (ends U u) (ends V v)).mp uv) (w U u V v)
      (hit U u au) (hit V v av)).2
    exact rev ((G.red ea (ends U u)).mp au)
      (e.trans (G.triangle ea (ends U u) (ends V v) au av uv).1)
  have eq := sameAtBlock bx bp ((c D (by simp [S]) B (by simp [S])).mpr
    (bd.endSymm all eb d)) r (reverseRed M (hit D (by simp [S]) ad))
  have e := eq.trans (sign B D (by simp [S]) (by simp [S]) m.left ad bd)
  have z := sign H K (by simp [S]) (by simp [S]) ah ak hk
  obtain ⟨y,_,obs,t,u⟩ := (all.testEnds blue H.val blue l).sample h {x,p,f K}
  have xy := (t x (by simp)).mp hx
  have xk := reverseRed M (hit K (by simp [S]) ak)
  have ky := (t (f K) (by simp)).mp ((c K (by simp [S]) H (by simp [S])).mpr
    (hk.endSymm all eh k))
  have eq' : M.L x p = M.L x (f K) := by
    by_cases cy : C.val y
    · have n : M.L x y ≠ M.L x p := fun q ↦ avoid y q cy
      have g := (cyc xk rfl xy ky).1
      unfold Red at r xk
      omega
    have hp := (t p (by simp)).mpr ((u p (by simp)).resolve_right
      (m.order y p (mt obs.mp bh) cy np (avoid _ rfl)))
    exact sameAtBlock hx hp ((c K (by simp [S]) H (by simp [S])).mpr
      (hk.endSymm all eh k)) r xk
  have ab' := (G.red ea eb).mp m.left
  have ah' := (G.red ea eh).mp ah
  unfold arrow
  unfold Red at ab' ah'
  omega

end RACatalog.S0N2.RA79.PageCover.Vertex.EndDiagram
