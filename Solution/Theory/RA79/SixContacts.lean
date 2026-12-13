/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SixCycle

/-! # Incompatible contacts of a middle in the six-cycle -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A H I J P R W : Vertex M} {b : ℕ}
  {G : Diagram M} {s : Prop} {k : Vertex M → Fin 3}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})

theorem EndAt.either (i : I.EndAt b) (blue : Blue b) : I.AtEither := by
  rcases blue with rfl|rfl
  · exact .inr i
  exact .inl i

include free in
theorem EndNumbering.direction (n : EndNumbering G k) (i : I.AtEither) (w : W.AtEither)
    (iw : Arc G s I W) : (s → k W = k I + 1) ∧ (¬ s → k I = k W + 1) := by
  exact ⟨fun t ↦ n.advance _ _ i w ⟨iw.edge,iff_true_intro (iw.sign.mpr t)⟩,
    fun t ↦ n.advance _ _ w i ⟨iw.edge.symm free,iff_true_intro (iw.reverse.mpr t)⟩⟩

include free in
private theorem thirdStep (n : EndNumbering G k) (i : I.AtEither) (w : W.AtEither)
    (h : H.AtEither) (p : P.AtEither) (r : R.AtEither)
    (iw : Arc G s I W) (wh : Arc G s W H) (pr : Arc G s P R)
    (e : k R = k I) : k H = k P := by
  have a := n.direction free i w iw
  have d := n.direction free w h wh
  have t := n.direction free p r pr
  have rot : ∀ x : Fin 3, x + 1 + 1 + 1 = x := by decide
  by_cases u : s
  · rw [d.1 u,a.1 u,← e,t.1 u,rot]
  rw [t.2 u,e,a.2 u,d.2 u,rot]

include free finite in
/-- Suppose R and W of different colours miss one another. If I of
R's colour points to W, the incoming mixed row of R is contained
in that of I. This also works with all arrows reversed. -/
theorem EndNumbering.inheritRow (n : EndNumbering G k) (blue : Blue b)
    (i : I.EndAt (7 - b)) (w : W.EndAt (7 - b)) (r : R.EndAt (7 - b))
    (p : P.EndAt b) (e : k R = k I) (iw : Arc G s I W) (pr : Arc G s P R)
    (rw : ¬ R.Adj W) : I.Adj P := by
  have c := n.colours _ (br blue)
  have d := n.colours _ blue
  have ne : k R ≠ k W := by rw [e]; exact c.2.1 _ _ i w iw.edge
  have ri : ¬ R.Adj I := fun z ↦ c.2.1 _ _ r i z e
  have nr : ¬ R.Active b := fun a ↦ rw (c.2.2.1 _ _ r w (by rwa [bd blue]) ne)
  obtain ⟨T,t⟩ := (oneMid free blue r p (pr.edge.symm free)).resolve_left
    (fun ⟨_,m⟩ ↦ nr ⟨_,_,p,m⟩)
  obtain ⟨⟨H,h,wh⟩,_⟩ := arcsAt free finite G s blue w
  have hp := thirdStep free n (i.either (br blue)) (w.either (br blue)) (h.either blue)
    (p.either blue) (r.either (br blue)) iw wh pr e
  have ht := t.sameEnd free (br blue) (by rwa [bd blue] : H.EndAt (7 - (7 - b)))
    (fun z ↦ d.2.1 _ _ h p z hp)
  have wp : ¬ W.Adj P := by
    intro z
    have pw := pr.parallel free (br blue)
      (by rwa [bd blue] : P.EndAt (7 - (7 - b)))
      r w (z.symm free) rw
    exact d.2.1 _ _ p h (pw.chord free wh blue p w h) hp.symm
  have wt := t.covers free wp (fun z ↦ rw (z.symm free))
  by_contra ip
  exact iw.join free (wh.prev free (wt.symm free) (ht.symm free))
    (t.covers free ip (fun z ↦ ri (z.symm free)))

include free finite in
/-- A middle seeing a neighbour of the centre at its own end cannot
simultaneously see an opposite neighbour of the other sign at a vertex
of the centre's colour. -/
theorem Mid.noDualContact (m : Mid I J A b) (n : EndNumbering G k) (blue : Blue b)
    (i : I.EndAt (7 - b)) (j : J.EndAt b) (w : W.EndAt (7 - b))
    (r : R.EndAt (7 - b)) (p : P.EndAt b) (e : k R = k I)
    (ij : Arc G s I J) (pr : Arc G s P R) (iw : I.Adj W) (wa : W.Adj A) :
    ¬ A.Adj P := by
  intro ap
  obtain ⟨D,_,id,jd⟩ := (triangleAtBoth free finite blue i j ij.edge).1
  have x := G.transfer m m.left m.right wa iw id (jd.symm free)
  have u : Arc G s I W := ⟨iw,x.symm.trans ij.sign⟩
  have ra := m.sameEnd free blue r (fun z ↦ (n.colours _ (br blue)).2.1 _ _ r i z e)
  have rw := (pr.next free ra (ap.symm free)).join free (u.next free wa m.right)
  have ip := n.inheritRow free finite blue i w r p e u pr rw
  have c := n.colours _ (br blue)
  have d := n.colours _ blue
  have ne : k P ≠ k J := by
    intro pj
    have y := G.colourAlignment free (linkedOfFinite free finite) blue c d i j r p
      ij.edge (pr.edge.symm free) e pj
    have a := ij.sign
    have l := pr.reverse
    clear * - a y l
    tauto
  exact m.misses free (ip.symm free) (d.link free finite blue i p j ip ij.edge ne) (ap.symm free)

end RACatalog.S0N2.RA79.PageCover.Vertex
