/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OrderedSigns

/-! # The fourth return -/
@[expose] public section
namespace RACatalog.S0N2.RA79.OrderedTable
open Deletion
variable {Y : Type*} {g : OrderedTable Y} {k d : ℕ} {A B C D E P Q R T : Y}

theorem Turn.four (p : g.Turn k A B P) (q : g.Turn (7 - k) B C Q) (r : g.Turn k C D R)
    (t : g.Turn (7 - k) D E T) (ab : g.Arrow d A B) (bc : g.Arrow d B C)
    (cd : g.Arrow d C D) (de : g.Arrow d D E) (ca : g.Arrow d C A)
    (db : g.Arrow d D B) (ec : g.Arrow d E C) :
    g.Hit P D ∧ ¬ g.Hit A E := by
  obtain ⟨tb, _, _, rp, rt, tq⟩ := p.signs q r t ab bc cd de ca db ec
  have ne : d ≠ 3 - d := by have h := ab.red; unfold Red at h; omega
  have pt : ¬ g.Hit P T := by
    intro h
    have e := (g.cycle rp.hit rt.hit h).1
    rw [rt.fwd, rp.fwd] at e
    exact ne e
  have tp : ¬ g.Hit T P := by
    intro h
    have e := (g.cycle rt.hit rp.hit h).1
    rw [rt.fwd, rp.fwd] at e
    exact ne e
  have ta := (p.cover T).resolve_right (fun h => h.elim tb tp)
  have be : ¬ g.Hit B E := by
    intro h
    have e := (g.cycle db.hit de.hit h).1
    rw [db.fwd, de.fwd] at e
    exact ne e
  have bt : ¬ g.Hit B T := fun h => tb (g.reflect p.right t.marker h)
  have pd : g.Hit P D := by
    by_contra h
    have e := t.down P h pt
    rw [bd p.blue] at e
    exact g.blue p.blue (p.up B q.self p.outer) e (t.up B be bt)
  refine ⟨pd, ?_⟩
  intro ae
  have adir := (g.cycle ca.hit ec.flip.hit ae).2.trans ca.fwd
  have e := t.left
  rw [bd p.blue] at e
  have dp := g.contact p.middle e pd
  have at' := g.contact t.middle p.left ta
  have dp' := (p.direction t.first db.hit dp).trans (congrArg (3 - ·) db.fwd)
  have dt' := (t.direction t.first de.hit t.inner).trans (congrArg (3 - ·) de.fwd)
  have atdir := (t.direction p.first ae at').trans (congrArg (3 - ·) adir)
  obtain ⟨z, tz, zd⟩ := t.bend ab.red
  have miss : ∀ {X}, g.Hit D X → g.L D X = 3 - d → ¬ g.Hit z X :=
    fun hx ex hz => ne ((g.early ab.red zd hz hx).2.symm.trans ex)
  have zc := miss cd.flip.hit cd.rev
  have zp := miss dp dp'
  have zt := miss t.inner dt'
  have zq : ¬ g.Hit z Q := fun h => ne (tq.fwd.symm.trans (g.early ab.red tz tq.hit h).1)
  have zb := (q.cover z).resolve_right (fun h => h.elim zc zq)
  have avoid : ∀ {X}, g.fresh X → g.Hit X B → g.L X T = 3 - d → ¬ g.Hit z X := by
    intro X hx xb xt zx
    have xz := g.back hx p.last zx zb xb
    have hit : g.Hit X T := by unfold Hit; rw [xt]; exact rr ab.red
    exact ne ((g.late ab.red tz hit xz).1.symm.trans xt)
  have za := avoid p.first ab.hit atdir
  have zdm := avoid t.first db.hit dt'
  have e := t.down z zdm zt
  rw [bd p.blue] at e
  exact g.blue p.blue e (p.up T tb tp) (p.down z za zp)

end RACatalog.S0N2.RA79.OrderedTable
