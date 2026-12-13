/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ReturnControl
public import Solution.Theory.RA79.Window

/-!
# A splitter among ordinary anchors forces a whole signed tail

Suppose three points see the same red sign to a high sample. From a
point preceding the first, the two later points have opposite red
labels. A window argument forces a whole final segment of one of
these two signed neighbourhoods into the support of the sample.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndColumn
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
variable {X : Type*} {M : code.Rep X} {H K : Probe M} {a b d : ℕ} {u g p q : X}

/-- A splitter cannot be in the red support of either common probe. -/
theorem splitterMiss (r : Red a) (s : Red d)
    (ph : col H p = a) (qh : col H q = a)
    (up : M.L u p = d) (uq : M.L u q = 3 - d) : ¬ H.support u := by
  intro hit
  obtain ⟨i,h,v,w⟩ := (hit.and ((read H p).and (read H q))).exists
  have hp := (cyc s up h (by rw [v,ph]; exact r)).2
  have hq := (cyc (rr s) uq h (by rw [w,qh]; exact r)).2
  unfold Red at s
  omega

/-- The two later anchors can be in either order. A missed point
after each would give two windows with incompatible signs. -/
theorem anchorWindow (k : Blue b) (r : Red a) (s : Red d) (f : Far H b)
    (gh : col H g = a) (ph : col H p = a) (qh : col H q = a)
    (ug : M.L u g = b) (gp : M.L g p = b) (gq : M.L g q = b)
    (up : M.L u p = d) (uq : M.L u q = 3 - d) :
    (∀ x, M.L u x = d → M.L p x = b → H.support x) ∨
      (∀ y, M.L u y = 3 - d → M.L q y = b → H.support y) := by
  classical
  by_contra! bad
  obtain ⟨⟨x,ux,px,mx⟩,y,uy,qy,my⟩ := bad
  have mu := splitterMiss r s ph qh up uq
  obtain ⟨i,hi,nu,nx,ny,v,w,t⟩ :=
    ((f {u,x,y}).and ((neg mu).and ((neg mx).and ((neg my).and
      ((read H g).and ((read H p).and (read H q))))))).exists
  have uh := (hi u (by simp)).resolve_left nu
  have xh := (hi x (by simp)).resolve_left nx
  have yh := (hi y (by simp)).resolve_left ny
  have hg := rev r (v.trans gh)
  have eq := Window.unique k uh (rr r) s (rr s)
    ⟨g,p,x,ug,gp,px,xh,hg,rev r (w.trans ph),up,ux⟩
    ⟨g,q,y,ug,gq,qy,yh,hg,rev r (t.trans qh),uq,uy⟩
  unfold Red at s
  omega

theorem splitterTail (k : Blue b) (r : Red a) (s : Red d) (f : Far H b)
    (gh : col H g = a) (ph : col H p = a) (qh : col H q = a)
    (ug : M.L u g = b) (gp : M.L g p = b) (gq : M.L g q = b)
    (up : M.L u p = d) (uq : M.L u q = 3 - d) :
    CoversTail H u d b ∨ CoversTail H u (3 - d) b := by
  exact (anchorWindow k r s f gh ph qh ug gp gq up uq).imp
    (fun h ↦ ⟨p,up,h⟩) (fun h ↦ ⟨q,uq,h⟩)

end RACatalog.S0N2.RA79.EndColumn
