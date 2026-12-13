/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ColourCycle

/-! # Strict inclusion of neighbourhoods in the four-cycle case -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A I J H P Q R : Vertex M} {b : ℕ}
  {f g : Vertex M → Fin 3}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})

def TwoColours (M : code.Rep X) (b : ℕ) (g : Vertex M → Fin 3) : Prop :=
  EndColours M b g ∧ ¬ TriangleAt M b

include free finite in
theorem TwoColours.hits (c : TwoColours M b g) (blue : Blue b)
    (i : I.EndAt (7 - b)) (j : J.EndAt b) :
    ∃ P : Vertex M, P.EndAt b ∧ g P = g J ∧ I.Adj P := by
  obtain ⟨G⟩ := diagram free I
  obtain ⟨⟨P,p,ip⟩,Q,q,qi⟩ := arcsAt free finite G True blue i
  have e := c.1.2.1 _ _ q p (qi.chord free ip blue q i p)
  by_cases t : g P = g J
  · exact ⟨P,p,t,ip.edge⟩
  have k := c.1.2.2.2 c.2
  have a := k P p
  have l := k Q q
  have d := k J j
  exact ⟨Q,q,by omega,qi.edge.symm free⟩

include free finite in
theorem TwoColours.source (c : TwoColours M (7 - b) f) (blue : Blue b)
    (i : I.EndAt (7 - b)) (p : P.EndAt b) :
    ∃ Q : Vertex M, Q.EndAt (7 - b) ∧ f Q = f I ∧ Q.Adj P := by
  obtain ⟨Q,q,e,pq⟩ := c.hits free finite (br blue)
    (by rwa [bd blue] : P.EndAt (7 - (7 - b))) i
  exact ⟨Q,q,e,pq.symm free⟩

include free finite in
/-- In two colours every high neighbour of the middle A has a common
neighbour with A in the low colour of the centre. -/
theorem Mid.signsAtLeafEnd (m : Mid I J A b) (blue : Blue b)
    (c : TwoColours M (7 - b) f) (i : I.EndAt (7 - b)) (G : Diagram M)
    {d : ℕ} (r : Red d) :
    ∃ P : Vertex M, P.EndAt b ∧ A.Adj P ∧ G.label A P = d := by
  apply G.signsOfTriangles free blue (finite _ blue) _ r
  intro P p _
  obtain ⟨Q,q,e,qp⟩ := c.source free finite blue i p
  have qa := m.sameEnd free blue q (fun h ↦ c.1.2.1 _ _ q i h e)
  exact ⟨Q,qa.symm free,qp.symm free,.inr q⟩

include free finite in
/-- The middle sees a vertex of the colour opposite to that of the leaf. -/
theorem Mid.otherColour (m : Mid I J A b) (blue : Blue b)
    (c : TwoColours M (7 - b) f) (d : EndColours M b g)
    (i : I.EndAt (7 - b)) (j : J.EndAt b) :
    ∃ P : Vertex M, P.EndAt b ∧ g P ≠ g J ∧ A.Adj P := by
  obtain ⟨G⟩ := diagram free I
  obtain ⟨P,p,ap,e⟩ := m.signsAtLeafEnd free finite blue c i G ((G.red _ _).mp m.left)
  obtain ⟨Q,q,z,qp⟩ := c.source free finite blue i p
  have qa := m.sameEnd free blue q (fun h ↦ c.1.2.1 _ _ q i h z)
  refine ⟨P,p,fun h ↦ ?_,ap⟩
  have u : Arc G (G.arrow I J) A P := ⟨ap,by unfold Diagram.arrow; rw [e]⟩
  have v := G.colourAlignment free (linkedOfFinite free finite) blue c.1 d i j q p m.left qp z h
  exact u.join free ⟨qp,v.symm⟩ (qa.symm free)

include free finite in
/-- At a shared source, targets of different colours are adjacent.
No completeness within the end is assumed. -/
theorem EndColours.link (d : EndColours M b g) (blue : Blue b)
    (q : Q.EndAt (7 - b)) (p : P.EndAt b) (h : H.EndAt b)
    (qp : Q.Adj P) (qh : Q.Adj H) (ne : g P ≠ g H) : P.Adj H := by
  obtain ⟨G⟩ := diagram free Q
  obtain ⟨c,u⟩ := endColours free (linkedOfFinite free finite) (br blue)
    (by rwa [bd blue] : P.EndAt (7 - (7 - b)))
  apply (G.fullLink free blue q p h qp qh).mpr
  intro e
  exact ne (u.sameTarget free (linkedOfFinite free finite) d blue q p q h
    (show Arc G (G.arrow Q P) Q P from ⟨qp,Iff.rfl⟩) ⟨qh,e.symm⟩ rfl)

/-- Neighbours at end b in the colour of J. -/
def colourRow (b : ℕ) (g : Vertex M → Fin 3) (J I : Vertex M) : Set (Vertex M) :=
  {H | H.EndAt b ∧ g H = g J ∧ I.Adj H}

include free finite in
/-- A contact with the other colour strictly shrinks the row towards
the colour of the leaf. This implication works in either cycle. -/
theorem Mid.shrinkRow (m : Mid I J A b) (blue : Blue b)
    (c : EndColours M (7 - b) f) (d : EndColours M b g)
    (i : I.EndAt (7 - b)) (j : J.EndAt b)
    (p : P.EndAt b) (ne : g P ≠ g J) (ap : A.Adj P)
    (q : Q.EndAt (7 - b)) (e : f Q = f I) (qp : Q.Adj P) :
    ¬ Q.Adj J ∧ colourRow b g J Q ⊂ colourRow b g J I := by
  obtain ⟨G⟩ := diagram free I
  have qa := m.sameEnd free blue q (fun u ↦ c.2.1 _ _ q i u e)
  have qj : ¬ Q.Adj J := by
    intro h
    have pj := d.link free finite blue q p j qp h ne
    have z := G.transfer m h qa (ap.symm free) qp qp pj
    have y := G.cycSign qp h pj
    clear * - z y
    tauto
  refine ⟨qj,fun H ⟨h,u,qh⟩ ↦ ⟨h,u,?_⟩,fun sub ↦ qj (sub (show J ∈ colourRow b g J I from
    ⟨j,rfl,m.left⟩)).2.2⟩
  have ph := d.link free finite blue q p h qp qh (by rwa [u])
  have ha : ¬ H.Adj A := by
    intro t
    have x := G.cycSign qp qa (ap.symm free)
    have y := G.cycSign qh qa t
    have z := G.cycSign qp qh ph
    clear * - x y z
    tauto
  exact Adj.symm free (by_contra fun n ↦ ha (m.covers free n (fun z ↦ d.2.1 _ _ h j z u)))

end RACatalog.S0N2.RA79.PageCover.Vertex
