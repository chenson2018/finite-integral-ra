/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.RowObstruction
import Mathlib.Order.Preorder.Finite

/-! # The directed four-cycle of colours is impossible -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {I J P Q U V : Vertex M} {b : ℕ}
  {f g : Vertex M → Fin 3}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})

/-- J belongs to an inclusion-minimal neighbourhood from the colour of U. -/
def InMinimal (b : ℕ) (g f : Vertex M → Fin 3) (J U : Vertex M) : Prop :=
  ∃ Q : Vertex M, Q.EndAt (7 - b) ∧ f Q = f U ∧ J.Adj Q ∧ LeastRow b f g J Q

theorem LeastRow.change (h : LeastRow b f g V Q) (e : g J = g V) : LeastRow b f g J Q := by
  simpa only [LeastRow,colourRow,e] using h

include free finite in
/-- Every row has a contact belonging to some minimal row, by shrinking
the original row and picking a contact in the result. -/
theorem TwoColours.hitMinimal (d : TwoColours M b g) (blue : Blue b)
    (i : I.EndAt (7 - b)) (v : V.EndAt b) :
    ∃ J : Vertex M, J.EndAt b ∧ g J = g V ∧ I.Adj J ∧ InMinimal b g f J I := by
  obtain ⟨Q,q,e,sub,minQ⟩ := leastRowBelow free f g V i
  obtain ⟨J,j,w,qj⟩ := d.hits free finite blue q v
  exact ⟨J,j,w,(sub (show J ∈ colourRow b g V Q from ⟨j,w,qj⟩)).2.2,
    Q,q,e,qj.symm free,minQ.change w⟩

include free finite in
private theorem smallestAmong (blue : Blue b)
    (c : TwoColours M (7 - b) f) (d : TwoColours M b g)
    (u : U.EndAt (7 - b)) (_v : V.EndAt b) :
    ∃ Q : Vertex M, Q.EndAt (7 - b) ∧ f Q = f U ∧
      ∃ P : Vertex M, P.EndAt b ∧ g P ≠ g V ∧ Q.Adj P ∧ LeastRow (7 - b) g f Q P ∧
      ∀ R : Vertex M, R.EndAt (7 - b) → f R = f U →
      ∀ W : Vertex M, W.EndAt b → g W ≠ g V → R.Adj W → LeastRow (7 - b) g f R W →
        ¬ colourRow b g V R ⊂ colourRow b g V Q := by
  let S := {Q : Vertex M | Q.EndAt (7 - b) ∧ f Q = f U ∧
    ∃ P : Vertex M, P.EndAt b ∧ g P ≠ g V ∧ Q.Adj P ∧ LeastRow (7 - b) g f Q P}
  have sm : S.Finite := (finite _ (br blue)).subset fun _ h ↦ h.1
  have non : S.Nonempty := by
    obtain ⟨A,B,a,l,ab⟩ := d.1.1
    have other : ∃ W : Vertex M, W.EndAt b ∧ g W ≠ g V := by
      by_cases e : g A = g V
      · exact ⟨B,l,by rw [← e]; exact ab.symm⟩
      exact ⟨A,a,e⟩
    obtain ⟨W,w,n⟩ := other
    obtain ⟨Q,q,t,_,P,p,h,qp,k⟩ := c.hitMinimal free finite (f := g) (br blue)
      (by rwa [bd blue] : W.EndAt (7 - (7 - b))) u
    rw [bd blue] at p
    exact ⟨Q,q,t,P,p,by rwa [h],qp,k⟩
  obtain ⟨Q,⟨q,e,P,p,n,qp,k⟩,h⟩ := sm.exists_minimalFor (colourRow b g V) S non
  exact ⟨Q,q,e,P,p,n,qp,k,fun R r t W w z rw' m lt ↦
    lt.2 (h (j := R) ⟨r,t,W,w,z,rw',m⟩ lt.1)⟩

include free finite in
/-- Pick J in a minimal row towards V. Every I of the colour of U in
a minimal column from V sees J and cannot centre that edge. -/
theorem TwoColours.forceAt (d : TwoColours M b g) (c : TwoColours M (7 - b) f)
    (blue : Blue b) (u : U.EndAt (7 - b)) (v : V.EndAt b) :
    ∃ J : Vertex M, J.EndAt b ∧ g J = g V ∧ InMinimal b g f J U ∧
      ∀ I : Vertex M, I.EndAt (7 - b) → f I = f U → InMinimal (7 - b) f g I V →
        I.Adj J ∧ ¬ CanCentre I J b := by
  obtain ⟨Q,q,e,P,p,n,qp,minP,minQ⟩ := smallestAmong free finite blue c d u v
  obtain ⟨J,j,w,qj,L,l,t,jl,minL⟩ := d.hitMinimal free finite (f := f) blue q v
  refine ⟨J,j,w,⟨L,l,t.trans e,jl,minL⟩,?_⟩
  rintro I i z ⟨H,h,s,ih,minH⟩
  rw [bd blue] at h
  have eq := e.trans z.symm
  have p' : P.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have d' : TwoColours M (7 - (7 - b)) g := by rwa [bd blue]
  obtain ⟨ip,_,sub,_⟩ := LeastRow.compareColumns free finite blue c d i q h p eq
    (by rwa [s]) ih qp minH (minP.change eq.symm)
  have ij := (sub.1 (show J ∈ colourRow b g H Q from ⟨j,w.trans s.symm,qj⟩)).2.2
  refine ⟨ij,fun centre ↦ ?_⟩
  obtain ⟨A,m,a⟩ := centre.interpolate blue
  obtain ⟨W,r,k,aw⟩ := m.otherColour free finite blue c d.1 i j
  have r' : W.EndAt (7 - (7 - b)) := by rwa [bd blue]
  obtain ⟨R,y,bx,wr,T,h',xt,rt,minT⟩ := c.hitMinimal free finite (f := g) (br blue) r' u
  rw [bd blue] at h'
  have drop := m.dropBelow free finite a blue c d.1 i q j p eq (by rwa [w]) qp qj ip
    (fun _ ↦ minP.noCentre free finite (br blue) d' c.1 p' q rfl)
    r k aw y (bx.trans z.symm) (wr.symm free)
  exact minQ R y bx T h' (by rw [xt,← w]; exact k) rt minT
    (by simpa only [colourRow,w] using drop)

include free finite in
/-- The two choices of end force incompatible centres on a single edge. -/
theorem noFourCycle (blue : Blue b)
    (c : TwoColours M (7 - b) f) (d : TwoColours M b g)
    (u : U.EndAt (7 - b)) (v : V.EndAt b) : False := by
  have d' : TwoColours M (7 - (7 - b)) g := by rwa [bd blue]
  have v' : V.EndAt (7 - (7 - b)) := by rwa [bd blue]
  obtain ⟨J,j,w,y,h⟩ := d.forceAt free finite c blue u v
  obtain ⟨I,i,z,x,k⟩ := c.forceAt free finite d' (br blue) v' u
  rw [bd blue] at k
  obtain ⟨ij,n⟩ := h I i z x
  exact (oneCentre free blue i j ij).elim n (k J j w y).2

include free finite in
/-- With finite ends, each end contains a triangle even without a
prescribed choice of centres. -/
theorem triangleAtEachEnd [Nonempty X] (blue : Blue b) : TriangleAt M b := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨U,u,_⟩ := signedEnd (M := M) (br blue) x (.inl rfl)
  obtain ⟨V,v,_⟩ := signedEnd (M := M) blue x (.inl rfl)
  obtain ⟨f,c⟩ := endColours free (linkedOfFinite free finite) (br blue)
    (by rwa [bd blue] : V.EndAt (7 - (7 - b)))
  obtain ⟨g,d⟩ := endColours free (linkedOfFinite free finite) blue u
  by_contra n
  exact noFourCycle free finite blue
    ⟨c,mt (sameTriangleStatus free (linkedOfFinite free finite) blue).mpr n⟩ ⟨d,n⟩ u v

end RACatalog.S0N2.RA79.PageCover.Vertex
