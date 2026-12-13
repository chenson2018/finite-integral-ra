/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OrderedTable

/-! # The first three returns in an ordered table -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OrderedTable
open Deletion

variable {Y : Type*} {g : OrderedTable Y} {k d : ℕ} {A B C D P Q R : Y}

theorem Turn.pair (p : g.Turn k A B P) (q : g.Turn (7 - k) B C Q)
    (ab : g.Arrow d A B) (bc : g.Arrow d B C) (ca : g.Arrow d C A) :
    ¬ g.Hit P C ∧ ¬ g.Hit Q A ∧ g.Hit P Q ∧ g.Hit Q P := by
  have pc : ¬ g.Hit P C := fun h =>
    p.exclude C ca.hit bc.flip.hit (g.back q.last p.first h p.centre ca.hit)
  have qa : ¬ g.Hit Q A := fun h =>
    q.exclude A ab.hit ca.flip.hit (g.back p.first p.last h q.centre ab.hit)
  have pq := ((q.cover P).resolve_left p.leaf).resolve_left pc
  refine ⟨pc,qa,pq,?_⟩
  by_contra qp
  have cp := mt (g.reflect q.right p.marker) pc
  have v := g.advance q.blue (q.up C q.lastSelf q.outer) (p.down Q qa qp) cp
  exact g.blue q.blue (q.extreme P pc) v (p.diag.trans (bd p.blue).symm)

theorem triangleArrows (ab : g.Hit A B) (ba : g.Hit B A)
    (bc : g.Hit B C) (cb : g.Hit C B) (ca : g.Hit C A) (ac : g.Hit A C) :
    g.Arrow (g.L A B) A B ∧ g.Arrow (g.L A B) B C ∧ g.Arrow (g.L A B) C A := by
  obtain ⟨ac', bc'⟩ := g.cycle ab ac bc
  have ca' := (g.cycle bc ba ca).2.trans bc'
  exact ⟨⟨ab, rfl, by rw [(g.cycle bc ba ca).1, bc']⟩,
    ⟨ab, bc', by rw [(g.cycle ca cb ab).1, ca']⟩, ⟨ab, ca', ac'⟩⟩

/-- A bend from the third marker rules out its contact with the first end.
The three markers then form a directed triangle. -/
theorem Turn.three (p : g.Turn k A B P) (q : g.Turn (7 - k) B C Q) (r : g.Turn k C D R)
    (ab : g.Arrow d A B) (bc : g.Arrow d B C) (cd : g.Arrow d C D)
    (ca : g.Arrow d C A) (db : g.Arrow d D B) :
    ¬ g.Hit R A ∧ ∃ e, g.Arrow e P Q ∧ g.Arrow e Q R ∧ g.Arrow e R P := by
  obtain ⟨pc, _, pq, qp⟩ := p.pair q ab bc ca
  obtain ⟨_, rb', qr, rq⟩ := q.pair (Q := R) (by rw [bd p.blue]; exact r) bc cd db
  have ra : ¬ g.Hit R A := by
    intro h
    have ar := g.back p.first r.first h r.centre ca.flip.hit
    have cyc := triangleArrows ca.hit ca.flip.hit ar h r.centre r.inner
    rw [ca.fwd] at cyc
    obtain ⟨_, _, rc⟩ := cyc
    obtain ⟨z, rz, zc⟩ := r.bend ca.red
    have ne : d ≠ 3 - d := by omega
    have missC : ¬ g.Hit z C := fun hz =>
      ne (rc.fwd.symm.trans (g.early ca.red rz r.centre hz).1)
    have missR : ¬ g.Hit z R := fun hz =>
      ne ((g.early ca.red zc hz r.inner).2.symm.trans rc.rev)
    have missB : ¬ g.Hit z B := fun hz =>
      ne ((g.early ca.red zc hz bc.flip.hit).2.symm.trans bc.rev)
    have missA : ¬ g.Hit z A := fun hz =>
      ne ((g.early ca.red rz h hz).2.symm.trans (g.early ca.red zc hz ca.hit).1)
    have zp := ((p.cover z).resolve_left missA).resolve_left missB
    have zq := ((q.cover z).resolve_left missB).resolve_left missC
    have zd := ((r.cover z).resolve_left missC).resolve_right missR
    obtain ⟨rq', zq'⟩ := g.early ca.red rz rq zq
    obtain ⟨zq'', pq'⟩ := g.cycle zp zq pq
    have zd' := (g.early ca.red zc zd cd.hit).1
    have missD : ¬ g.Hit P D := fun hz =>
      ne (zq'.symm.trans (zq''.trans (((g.cycle zp zd hz).1).symm.trans zd')))
    have pr := ((r.cover P).resolve_left pc).resolve_left missD
    have eq := (g.cycle pr pq rq).1
    rw [(g.cycle pr pq rq).2.symm, rq', rd ca.red] at eq
    rw [← pq', eq] at zq''
    exact ne (zq'.symm.trans zq'')
  have rp := ((p.cover R).resolve_left ra).resolve_left rb'
  have pr := g.back p.marker q.marker rp rq pq
  exact ⟨ra, _, triangleArrows pq qp qr rq rp pr⟩

end RACatalog.S0N2.RA79.OrderedTable
