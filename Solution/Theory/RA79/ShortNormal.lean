/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ShortEnd

/-! # Choosing a centre and its two neighbours at a short end -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {P H Q R : Vertex M}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
theorem shortNormal [Nonempty X] (blue : Blue b) (sm : Set.Finite {W : Vertex M | W.EndAt b})
    (few : ∀ I H J R : Vertex M, I.EndAt b → H.EndAt b → J.EndAt b → R.EndAt b →
      I ≠ H → I ≠ J → I ≠ R → H ≠ J → H ≠ R → J ≠ R →
      ∀ V : Vertex M, V.EndAt b → V = I ∨ V = H ∨ V = J ∨ V = R) :
    ∃ (G : Diagram M) (s : Prop) (I H J R : Vertex M), ShortEnd G s b I H J R := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨A,a,_,_⟩ := signedEnd (M := M) (br blue) x (.inl rfl)
  obtain ⟨G⟩ := diagram free A
  obtain ⟨⟨U,u,au⟩,⟨V,v,va⟩⟩ := arcsAtFinite free sm G True blue a
  have u' : U.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have v' : V.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have centre : ∃ H E : Vertex M, H.EndAt b ∧ Mid H A E (7 - b) := by
    rcases centreOnTriangle free (br blue) v' u' a va.edge (au.edge.symm free)
      (va.chord free au blue v a u) with c|c
    · obtain ⟨E,m⟩ := c.mid (br blue)
      exact ⟨V,E,v,m⟩
    obtain ⟨E,m⟩ := c.mid (br blue)
    exact ⟨U,E,u,m⟩
  obtain ⟨H,E,h,m⟩ := centre
  have h' : H.EndAt (7 - (7 - b)) := by rwa [bd blue]
  obtain ⟨D,d,hd,ad⟩ := m.openTriangle free (br blue) h'
  let s := G.arrow H A
  have ha : Arc G s H A := ⟨m.left,Iff.rfl⟩
  have dh := ha.prev free (hd.symm free) (ad.symm free)
  obtain ⟨I,i,ai⟩ := (arcsAtFinite free sm G s blue a).1
  obtain ⟨J,j,jd⟩ := (arcsAtFinite free sm G s blue d).2
  have ih := ha.prev free ((ha.chord free ai blue h a i).symm free) (ai.edge.symm free)
  have hj := dh.next free ((jd.chord free dh blue j d h).symm free) (jd.edge.symm free)
  have sm' : Set.Finite {W : Vertex M | W.EndAt (7 - (7 - b))} := by rwa [bd blue]
  obtain ⟨R,r,hr,ra,_⟩ := m.finiteCentre free G (br blue) sm' h' a
  rw [bd blue] at r
  have ij : I ≠ J := by
    intro e
    rw [← e] at hj
    have z := ih.reverse.symm.trans hj.sign
    clear * - z
    tauto
  have ne : H ≠ R := fun e ↦ ra (e ▸ m.left)
  have all := few I H J R i h j r (fun e ↦ irreflexive free H (e ▸ ih.edge)) ij
    (fun e ↦ hr (e ▸ ih.edge.symm free)) (fun e ↦ irreflexive free J (e ▸ hj.edge))
    ne (fun e ↦ hr (e ▸ hj.edge))
  obtain ⟨U,V,u,v,ru,rv,vu⟩ := r.twoNeighbours free blue sm
  have sides {W : Vertex M} (w : W.EndAt b) (rw : R.Adj W) : W = I ∨ W = J := by
    rcases all W w with e|e|e|e
    · exact .inl e
    · exact (hr (e ▸ rw.symm free)).elim
    · exact .inr e
    exact (irreflexive free _ (e ▸ rw : R.Adj R)).elim
  have pair : I.Adj R ∧ J.Adj R := by
    rcases sides u ru with rfl|rfl <;> rcases sides v rv with rfl|rfl
    · exact (vu rfl).elim
    · exact ⟨ru.symm free,rv.symm free⟩
    · exact ⟨rv.symm free,ru.symm free⟩
    exact (vu rfl).elim
  exact ⟨G,s,I,H,J,R,blue,sm,i,h,j,r,all,ih,hj,hr,pair.1,pair.2,ij,ne,
    ⟨A,a,ai.edge,m.left.symm free⟩,⟨D,d,dh.edge,jd.edge.symm free⟩⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
