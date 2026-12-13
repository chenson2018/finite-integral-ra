/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OrderedThree

/-! # Signs for four consecutive returns -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OrderedTable
open Deletion

variable {Y : Type*} {g : OrderedTable Y} {k d : ℕ} {A B C D E P Q R T : Y}

/-- The overlapping triangles of middles have the same direction as the ends.
The opposite direction would give a blue cycle through the second bend. -/
theorem Turn.signs (p : g.Turn k A B P) (q : g.Turn (7 - k) B C Q) (r : g.Turn k C D R)
    (t : g.Turn (7 - k) D E T) (ab : g.Arrow d A B) (bc : g.Arrow d B C)
    (cd : g.Arrow d C D) (de : g.Arrow d D E) (ca : g.Arrow d C A)
    (db : g.Arrow d D B) (ec : g.Arrow d E C) :
    ¬ g.Hit T B ∧ g.Arrow d P Q ∧ g.Arrow d Q R ∧ g.Arrow d R P ∧
      g.Arrow d R T ∧ g.Arrow d T Q := by
  obtain ⟨_, e, pq, qr, rp⟩ := p.three q r ab bc cd ca db
  obtain ⟨tb, f, qr', rt, tq⟩ := q.three (by rw [bd p.blue]; exact r) t bc cd de db ec
  have ef : e = f := qr.fwd.symm.trans qr'.fwd
  subst f
  suffices e = d by
    subst e
    exact ⟨tb, pq, qr, rp, rt, tq⟩
  by_contra ne
  have opp : 3 - e ≠ 3 - d := by
    intro h
    apply ne
    rw [← rd pq.red, h, rd ab.red]
  have diff : 3 - d ≠ d := by omega
  obtain ⟨z, qz, zb⟩ := q.bend ab.red
  have za : ¬ g.Hit z A := fun h =>
    diff (ab.rev.symm.trans (g.early ab.red zb h ab.flip.hit).2)
  have zd : ¬ g.Hit z D := fun h =>
    diff (db.rev.symm.trans (g.early ab.red zb h db.flip.hit).2)
  have zp : ¬ g.Hit z P := fun h =>
    opp (pq.rev.symm.trans (g.early ab.red qz pq.flip.hit h).1)
  have zt : ¬ g.Hit z T := fun h =>
    opp (tq.rev.symm.trans (g.early ab.red qz tq.flip.hit h).1)
  have tp : ¬ g.Hit T P := by
    intro h
    obtain ⟨h₁, h₂⟩ := g.cycle h rt.flip.hit rp.flip.hit
    rw [rt.rev] at h₁
    rw [rp.rev] at h₂
    omega
  exact g.blue p.blue ((t.down z zd zt).trans (bd p.blue)) (p.up T tb tp) (p.down z za zp)

end RACatalog.S0N2.RA79.OrderedTable
