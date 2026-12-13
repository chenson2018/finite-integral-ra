/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OrderedFour

/-! # A shortcut for five consecutive centred returns -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OrderedTable
open Deletion
variable {Y : Type*} {g : OrderedTable Y} {k d : ℕ} {A B C D E F P Q R T V : Y}

theorem Arrow.join (ab : g.Arrow d A B) (cb : g.Arrow d C B) : ¬ g.Hit A C := by
  intro ac
  obtain ⟨u,v⟩ := g.cycle ac ab.hit cb.hit
  rw [ab.fwd,← v,cb.fwd] at u
  omega

/-- In the absence of the shortcut, the last end sends identical red
arrows to the second middle and the penultimate end. -/
theorem Turn.shortcut (p : g.Turn k A B P) (q : g.Turn (7 - k) B C Q)
    (r : g.Turn k C D R) (t : g.Turn (7 - k) D E T) (v : g.Turn k E F V)
    (ab : g.Arrow d A B) (bc : g.Arrow d B C) (cd : g.Arrow d C D)
    (de : g.Arrow d D E) (ef : g.Arrow d E F)
    (ca : g.Arrow d C A) (db : g.Arrow d D B) (ec : g.Arrow d E C)
    (fd : g.Arrow d F D) : g.Hit A F ∧ ¬ g.Hit B F := by
  have r' : g.Turn (7 - (7 - k)) C D R := by rwa [bd p.blue]
  have v' : g.Turn (7 - (7 - k)) E F V := by rwa [bd p.blue]
  obtain ⟨qe,bf⟩ := q.four r' t v' bc cd de ef db ec fd
  refine ⟨g.reflect v.right p.first ?_,bf⟩
  by_contra fa
  have fb : ¬ g.Hit F B := fun h ↦ bf (g.reflect v.right p.last h)
  have fp := ((p.cover F).resolve_left fa).resolve_left fb
  have fq := ((q.cover F).resolve_left fb).resolve_left (fd.join cd)
  have pq := (p.signs q r t ab bc cd de ca db ec).2.1
  have u := (g.cycle fp fq pq.hit).1
  rw [← (g.cycle fp fq pq.hit).2,pq.fwd] at u
  have eq := g.contact q.middle v.left qe
  have w := (g.cycle ef.flip.hit fq eq).1
  rw [ef.rev,rd ab.red] at w
  omega

end RACatalog.S0N2.RA79.OrderedTable
