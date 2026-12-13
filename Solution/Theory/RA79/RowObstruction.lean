/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ColumnComparison

/-! # Comparing a sampled return with a forced return on a different colour -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A I J P Q R U V : Vertex M} {b : ℕ}
  {f g : Vertex M → Fin 3}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})

include free finite in
/-- The witnesses of descent for I also give descent below Q. The
extra comparison uses a representative of a potential new neighbour H
as the first endpoint of two conflicting interpolations. -/
theorem Mid.dropBelow (m : Mid I J A b) (u : Interpolates I J A b)
    (blue : Blue b) (c : TwoColours M (7 - b) f) (d : EndColours M b g)
    (i : I.EndAt (7 - b)) (q : Q.EndAt (7 - b)) (j : J.EndAt b) (p : P.EndAt b)
    (e : f Q = f I) (ne : g P ≠ g J) (qp : Q.Adj P) (qj : Q.Adj J) (ip : ¬ I.Adj P)
    (no : ∀ B, ¬ Mid P Q B (7 - b))
    (v : V.EndAt b) (w : g V ≠ g J) (av : A.Adj V)
    (r : R.EndAt (7 - b)) (z : f R = f I) (rv : R.Adj V) :
    colourRow b g J R ⊂ colourRow b g J Q := by
  obtain ⟨B,t,k⟩ := forcedMiddle free blue q p qp no
  have forced : ¬ CanCentre P Q (7 - b) := by
    intro l
    obtain ⟨_,h⟩ := l.mid (br blue)
    exact no _ h
  have ab := m.sameColour free finite t blue c i q e
  have ap : ¬ A.Adj P := fun x ↦ (m.shrinkRow free finite blue c.1 d i j p ne x q e qp).1 qj
  have rj := (m.shrinkRow free finite blue c.1 d i j v w av r z rv).1
  have ra := m.sameEnd free blue r (fun h ↦ c.1.2.1 _ _ r i h z)
  refine ⟨fun H ⟨h,s,rh⟩ ↦ ⟨h,s,?_⟩,fun sub ↦ rj (sub (show J ∈ colourRow b g J Q from
    ⟨j,rfl,qj⟩)).2.2⟩
  by_contra qh
  have hj : ¬ H.Adj J := fun a ↦ d.2.1 _ _ h j a s
  have vh := d.link free finite blue r v h rv rh (by rwa [s])
  have ha : ¬ H.Adj A := by
    intro a
    exact noFourClique free rv rh ra vh (av.symm free) a
  have bh := (t.crossTest free blue u k hj ha ip qh ab).resolve_left ap
  have grow := (t.growRow free finite blue c.1 d q p forced h (by rw [s]; exact ne.symm)
    bh r (z.trans e.symm) rh).2
  exact rj (grow.1 (show J ∈ colourRow b g H Q from ⟨j,s.symm,qj⟩)).2.2

end RACatalog.S0N2.RA79.PageCover.Vertex
