/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.TwoColourRows
public import Solution.Theory.RA79.StableRows

/-! # When one neighbourhood shrinks and the other grows -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A I J H P Q R T : Vertex M} {b : ℕ}
  {f g : Vertex M → Fin 3}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})

include free in
theorem noFourClique (ij : I.Adj J) (ip : I.Adj P) (iq : I.Adj Q)
    (jp : J.Adj P) (jq : J.Adj Q) : ¬ P.Adj Q := by
  intro pq
  obtain ⟨G⟩ := diagram free I
  have a := G.cycSign ij ip jp
  have c := G.cycSign ij iq jq
  have d := G.cycSign ip iq pq
  clear * - a c d
  tauto

include free in
/-- H and P are of the same colour. If H centres HI, the return on
that edge must omit Q at its middle, forcing contact with H. -/
theorem Mid.inheritContact (m : Mid I J A b) (t : Mid H I T (7 - b)) (blue : Blue b)
    (p : P.EndAt b) (ph : ¬ P.Adj H) (jh : J.Adj H)
    (ap : A.Adj P) (qa : Q.Adj A) (qi : ¬ Q.Adj I) (qp : Q.Adj P) : Q.Adj H := by
  have tj : ¬ T.Adj J := fun z ↦ t.misses free jh (m.left.symm free) (z.symm free)
  have ta := m.covers free (t.disjoint free t).1 tj
  have pt := t.sameEnd free (br blue) (by rwa [bd blue] : P.EndAt (7 - (7 - b))) ph
  exact by_contra fun h ↦ noFourClique free ap (qa.symm free) (ta.symm free)
    (qp.symm free) pt (t.covers free h qi)

include free finite in
/-- If the leaf cannot centre, the comparison for the other colour
is strict in the opposite direction. -/
theorem Mid.growRow (m : Mid I J A b) (blue : Blue b)
    (c : EndColours M (7 - b) f) (d : EndColours M b g)
    (i : I.EndAt (7 - b)) (j : J.EndAt b) (forced : ¬ CanCentre J I (7 - b))
    (p : P.EndAt b) (ne : g P ≠ g J) (ap : A.Adj P)
    (q : Q.EndAt (7 - b)) (e : f Q = f I) (qp : Q.Adj P) :
    ¬ I.Adj P ∧ colourRow b g P I ⊂ colourRow b g P Q := by
  have ip : ¬ I.Adj P := fun u ↦ m.misses free (u.symm free)
    (d.link free finite blue i p j u m.left ne) (ap.symm free)
  have qi : ¬ Q.Adj I := fun u ↦ c.2.1 _ _ q i u e
  refine ⟨ip,fun H ⟨h,w,ih⟩ ↦ ⟨h,w,?_⟩,fun sub ↦ ip (sub (show P ∈ colourRow b g P Q from
    ⟨p,rfl,qp⟩)).2.2⟩
  have jh := d.link free finite blue i j h m.left ih (by rw [w]; exact ne.symm)
  have j' : J.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have h' : H.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have k := (centreOnTriangle free (br blue) j' h' i (m.left.symm free)
    (ih.symm free) jh).resolve_left forced
  obtain ⟨_,t⟩ := k.mid (br blue)
  exact m.inheritContact free t blue p (fun u ↦ d.2.1 _ _ p h u w.symm) jh ap
    (m.sameEnd free blue q qi) qi qp

def LeastRow (b : ℕ) (f g : Vertex M → Fin 3) (J I : Vertex M) : Prop :=
  ∀ Q : Vertex M, Q.EndAt (7 - b) → f Q = f I → ¬ colourRow b g J Q ⊂ colourRow b g J I

include free in
/-- Minimise the row within a prescribed source colour and below
a prescribed initial neighbourhood. -/
theorem leastRowBelow (f g : Vertex M → Fin 3) (J : Vertex M)
    (i : I.EndAt (7 - b)) :
    ∃ Q : Vertex M, Q.EndAt (7 - b) ∧ f Q = f I ∧
      colourRow b g J Q ⊆ colourRow b g J I ∧ LeastRow b f g J Q := by
  let S := {Q : Vertex M | Q.EndAt (7 - b) ∧ f Q = f I ∧
    colourRow b g J Q ⊆ colourRow b g J I}
  let T := {H : Vertex M | H.EndAt b ∧ g H = g J}
  have eq (R : Vertex M) : rowOn T True R = colourRow b g J R := by
    ext H
    simp only [rowOn,colourRow,T,Set.mem_ofPred_eq,iff_true,and_assoc]
  have u : I ∈ S := ⟨i,rfl,Set.Subset.rfl⟩
  obtain ⟨Q,⟨q,e,k⟩,h⟩ := minimalRowOn free (S := S) ⟨I,u⟩ T True
  refine ⟨Q,q,e,k,fun R r w lt ↦ h R ⟨r,w.trans e,lt.1.trans k⟩ ?_⟩
  rwa [eq,eq]

include free finite in
theorem LeastRow.noCentre (minim : LeastRow b f g J I) (blue : Blue b)
    (c : TwoColours M (7 - b) f) (d : EndColours M b g)
    (i : I.EndAt (7 - b)) (h : H.EndAt b) (w : g H = g J) : ¬ Mid I H A b := by
  intro m
  obtain ⟨P,p,ne,ap⟩ := m.otherColour free finite blue c d i h
  obtain ⟨Q,q,e,qp⟩ := c.source free finite blue i p
  have drop := (m.shrinkRow free finite blue c.1 d i h p ne ap q e qp).2
  exact minim Q q e (by simpa only [colourRow,w] using drop)

end RACatalog.S0N2.RA79.PageCover.Vertex
