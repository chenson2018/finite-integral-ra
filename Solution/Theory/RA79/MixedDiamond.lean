/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ReturnBridge
public import Solution.Theory.RA79.BridgeChain

/-! # A mixed edge with triangles at both ends -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {A B : Vertex M}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
/-- Among six alternating end limits sampled by five directed red pairs,
either a consecutive pair is adjacent or the last vertex sees the
first or third vertex. -/
theorem jointChain {C D E H : Vertex M}
    (m : JointEdge A B 3 1) (n : JointEdge B C 4 1) (o' : JointEdge C D 3 1)
    (p : JointEdge D E 4 1) (q : JointEdge E H 3 1) :
    A.Adj B ∨ B.Adj C ∨ C.Adj D ∨ D.Adj E ∨ E.Adj H ∨ A.Adj H ∨ C.Adj H := by
  by_contra! bad
  obtain ⟨ab,bc,cd,de,eh,ah,ch⟩ := bad
  obtain ⟨_,r⟩ := m.bridge free (.inl rfl) (.inl rfl) ab
  obtain ⟨_,s⟩ := n.bridge free (.inr rfl) (.inl rfl) bc
  obtain ⟨_,t⟩ := o'.bridge free (.inl rfl) (.inl rfl) cd
  obtain ⟨_,u⟩ := p.bridge free (.inr rfl) (.inl rfl) de
  obtain ⟨_,v⟩ := q.bridge free (.inl rfl) (.inl rfl) eh
  exact noBridgeChain free r s t u v ah ch

include free in
theorem mixedEdge [Nonempty X] :
    ∃ A B : Vertex M, A.EndAt 4 ∧ B.EndAt 3 ∧ A.Adj B := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨A,a,_⟩ := signedEnd (M := M) (.inr rfl) x (.inl rfl)
  obtain ⟨B,l,m⟩ := a.jointEdge (.inl rfl : Blue 3) (.inl rfl)
  obtain ⟨C,c,n⟩ := l.jointEdge (.inr rfl : Blue 4) (.inl rfl)
  obtain ⟨D,d,o'⟩ := c.jointEdge (.inl rfl : Blue 3) (.inl rfl)
  obtain ⟨E,e,p⟩ := d.jointEdge (.inr rfl : Blue 4) (.inl rfl)
  obtain ⟨H,h,q⟩ := e.jointEdge (.inl rfl : Blue 3) (.inl rfl)
  rcases jointChain free m n o' p q with r|r|r|r|r|r|r
  · exact ⟨A,B,a,l,r⟩
  · exact ⟨C,B,c,l,r.symm free⟩
  · exact ⟨C,D,c,d,r⟩
  · exact ⟨E,D,e,d,r.symm free⟩
  · exact ⟨E,H,e,h,r⟩
  · exact ⟨A,H,a,h,r⟩
  exact ⟨C,H,c,h,r⟩

/-- A mixed edge lying on a triangle on each side. -/
def MixedDiamond (M : code.Rep X) :=
  ∃ b, Blue b ∧ ∃ A B L H : Vertex M, A.EndAt (7 - b) ∧ B.EndAt b ∧
    L.EndAt (7 - b) ∧ H.EndAt b ∧ A.Adj B ∧ A.Adj L ∧ B.Adj L ∧ A.Adj H ∧ B.Adj H

include free in
private theorem diamondOfTriangle {L : Vertex M} (blue : Blue b) (a : A.EndAt (7 - b))
    (l : L.EndAt (7 - b)) (s : B.EndAt b) (ab : A.Adj B) (lb : L.Adj B) (al : A.Adj L) :
    MixedDiamond M := by
  rcases centreOnTriangle free blue a l s ab lb al with p|p
  · obtain ⟨_,m⟩ := p.mid blue
    obtain ⟨H,h,ah,bh⟩ := m.openTriangle free blue a
    exact ⟨b,blue,A,B,L,H,a,s,l,h,ab,al,lb.symm free,ah,bh⟩
  obtain ⟨_,m⟩ := p.mid blue
  obtain ⟨H,h,lh,bh⟩ := m.openTriangle free blue l
  exact ⟨b,blue,L,B,A,H,l,s,a,h,lb,al.symm free,ab.symm free,lh,bh⟩

include free in
/-- There is a mixed edge with a common neighbour at each end. -/
theorem mixedDiamond [Nonempty X] : MixedDiamond M := by
  obtain ⟨A,B,a,s,ab⟩ := mixedEdge free
  obtain ⟨D,ad,bd',h⟩ := mixedTriangle free (.inl rfl : Blue 3) a s ab
  cases h with
  | inl d =>
    exact diamondOfTriangle free (.inr rfl : Blue 4) s d a
      (ab.symm free) (ad.symm free) bd'
  | inr d => exact diamondOfTriangle free (.inl rfl : Blue 3) a d s ab (bd'.symm free) ad

end RACatalog.S0N2.RA79.PageCover.Vertex
