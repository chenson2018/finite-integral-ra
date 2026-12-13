/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SixRows
public import Solution.Theory.RA79.PathConflict

/-! # Centres forced by two minimal columns -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B H I J P Q : Vertex M} {b : ℕ}
  {f g : Vertex M → Fin 3}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})

include free finite in
/-- Take two minimal columns J and P of different colours. Every contact
from the support of P into the colour of J extends to the support of J.
On the resulting edges the centre must be at the column end. -/
theorem LeastRow.forcePair (blue : Blue b)
    (c : EndColours M (7 - b) f) (d : EndColours M b g)
    (i : I.EndAt (7 - b)) (q : Q.EndAt (7 - b)) (j : J.EndAt b) (p : P.EndAt b)
    (e : f Q = f I) (ne : g P ≠ g J) (ij : I.Adj J) (qp : Q.Adj P)
    (minJ : LeastRow (7 - b) g f I J) (minP : LeastRow (7 - b) g f I P) :
    ∀ R : Vertex M, R.EndAt b → g R = g J → Q.Adj R → I.Adj R ∧ ¬ CanCentre I R b := by
  intro R r w qr
  obtain ⟨ip,qj,sub,_⟩ := compareEnds free finite blue c d i q j p e ne ij qp minJ minP
  have ir := (sub.1 (show R ∈ colourRow b g J Q from ⟨r,w,qr⟩)).2.2
  refine ⟨ir,fun centre ↦ ?_⟩
  have d' : EndColours M (7 - (7 - b)) g := by rwa [bd blue]
  obtain ⟨_,u,_⟩ := forcedMiddle free blue i j ij
    (fun _ ↦ minJ.noMiddle free finite (br blue) d' c (by rwa [bd blue]) i rfl)
  obtain ⟨B,t,v⟩ := forcedMiddle free blue q p qp
    (fun _ ↦ minP.noMiddle free finite (br blue) d' c (by rwa [bd blue]) q e)
  obtain ⟨A,m,a⟩ := centre.interpolate blue
  have nr : g P ≠ g R := by rwa [w]
  -- Use J as a test in place of R.
  have jb := (t.crossTest free blue a v (fun h ↦ d.2.1 _ _ j r h w.symm)
    (fun h ↦ (m.disjoint free u).1 (h.symm free)) ip qj
    (m.samePart free finite t blue c i q e r)).resolve_left
      (fun ap ↦ (m.shrinkRow free finite blue c d i r p nr ap q e qp).1 qr)
  have qa := m.sameEnd free blue q (fun z ↦ c.2.1 _ _ q i z e)
  have ib := t.sameEnd free blue i (fun z ↦ c.2.1 _ _ i q z e.symm)
  obtain ⟨G⟩ := diagram free I
  have rp := d.link free finite blue q r p qr qp nr.symm
  have x : Arc G (G.arrow I R) I R := ⟨ir,Iff.rfl⟩
  have y : Arc G (G.arrow I R) I J :=
    ⟨ij,G.colourAlignment free (linkedOfFinite free finite) blue c d i j i r ij ir rfl w⟩
  have z : Arc G (G.arrow I R) Q R :=
    ⟨qr,G.colourAlignment free (linkedOfFinite free finite) blue c d q r i r qr ir e.symm rfl⟩
  exact m.pathConflict free finite t blue i r qa ib (jb.symm free) x y z
    (z.prev free (qp.symm free) (rp.symm free)) rp

end RACatalog.S0N2.RA79.PageCover.Vertex
