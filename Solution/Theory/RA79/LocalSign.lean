/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SingleLocal
public import Solution.Theory.RA79.ProbeTurn
public import Solution.Theory.RA79.OrderedShortcut

/-! # Reading a red sign from a shared point of two opposite ends -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Filter Deletion Vertex
variable {X : Type*} {M : code.Rep X} {A B C H : Vertex M} {b d e : ℕ}

theorem Probe.Extreme.choose (a : A.EndAt b) : ∃ s : Probe M, s.Extreme A b := by
  choose x o t using a
  refine ⟨⟨x⟩,fun F ↦ (Probe.large F).mono fun i m ↦ ?_⟩
  exact ⟨fun n ↦ o i (m n),fun y r ↦ t i y (m r)⟩

namespace Vertex

theorem LocalCentre.shared (p : LocalCentre A B C b)
    (nr : ¬ ManyRootExtension M) (nm : ¬ EndPattern M) : ∃ x, A.val x ∧ B.val x := by
  obtain ⟨H,T,q,_,hb⟩ := p.before nr nm
  obtain ⟨x,_,⟨ax,bx⟩,_⟩ := ((q.ends.1.sample q.left).fromSupport.meetTest hb) ∅
  exact ⟨x,ax,bx⟩

/-- An internal edge fixes the sign even when the representatives
of both endpoints are changed independently. -/
structure LocalSign (A B : Vertex M) (d : ℕ) : Prop where
  red : Red d
  edge : ∃ u v, A.val u ∧ B.val u ∧ A.val v ∧ M.L u v = 3 - d

namespace LocalSign
variable (p : LocalSign A B d)

theorem choose (ba : B.Adj A) (shared : ∃ x, A.val x ∧ B.val x) :
    ∃ d, LocalSign A B d := by
  obtain ⟨u,a,b⟩ := shared
  obtain ⟨v,_,c,t⟩ := ba {u}
  have r := (t u (Finset.mem_singleton_self u)).mp b
  exact ⟨_,rr r,u,v,a,b,c,(rd r).symm⟩

theorem across (ab : AcrossEnds A B b) (nr : ¬ ManyRootExtension M) (nm : ¬ EndPattern M)
    (k : Blue b) (a : A.EndAt (7 - b)) (l : B.EndAt b) : ∃ d, LocalSign A B d := by
  apply choose (ab.2.sample l).fromSupport
  obtain ⟨C,p|p⟩ := ab.choose nr nm k a l
  · exact p.shared nr nm
  obtain ⟨x,u,v⟩ := p.shared nr nm
  exact ⟨x,v,u⟩

include p

theorem ordered {s t : Probe M} (x : s.Tests A.val) (y : t.Tests B.val)
    (ab : Red (s.L t)) (ba : Red (t.L s)) :
    s.L t = d ∧ t.L s = 3 - d := by
  obtain ⟨u,v,a,b,c,e⟩ := p.edge
  have sign : ∀ᶠ i in Probe.U X, M.L u (s.val i) = d := by
    apply ((x u).and (x v)).mono
    exact fun _ h ↦ (cyc (rr p.red) e (h.1.mp a) (h.2.mp c)).1.trans (rd p.red)
  constructor
  · obtain ⟨i,f,h⟩ := (sign.and (s.labels t)).exists
    obtain ⟨j,g,l⟩ := (h.and (y u)).exists
    exact g.symm.trans (cyc p.red f (l.mp b) (g.symm ▸ ab)).2
  obtain ⟨j,h,q⟩ := ((y u).and (t.labels s)).exists
  obtain ⟨i,f,g⟩ := (sign.and q).exists
  obtain ⟨l,m⟩ := cyc (h.mp b) rfl (f.symm ▸ p.red) (g.symm ▸ ba)
  exact g.symm.trans (m.trans (by rw [← f,l,rd (h.mp b)]))

theorem arrow (nr : ¬ ManyRootExtension M)
    (ab : AcrossEnds A B b) {s t : Probe M} (x : s.Extreme A (7 - b)) (y : t.Extreme B b) :
    (Probe.table nr).Arrow d s t := by
  have h := p.ordered x.tests y.tests (x.hit y.tests ab.1) (y.hit x.tests ab.2)
  exact ⟨p.red,h.1,h.2⟩

theorem reverse (ab : AcrossEnds A B b) (a : A.EndAt (7 - b)) (l : B.EndAt b) :
    LocalSign B A (3 - d) := by
  obtain ⟨u,_,m,n,_⟩ := p.edge
  obtain ⟨e,q⟩ := choose (ab.1.sample a).fromSupport ⟨u,n,m⟩
  obtain ⟨s,x⟩ := Probe.Extreme.choose a
  obtain ⟨t,y⟩ := Probe.Extreme.choose l
  have i := x.hit y.tests ab.1
  have j := y.hit x.tests ab.2
  rwa [← (p.ordered x.tests y.tests i j).2,(q.ordered y.tests x.tests j i).1]

theorem parallel (r : LocalCentre A B C b) (q : LocalSign A H e)
    (ah : EndFrom M A.val H.val (7 - b)) (hb : ¬ EndFrom M H.val B.val b)
    (h : H.EndAt b) : d = e := by
  obtain ⟨u,v,a,c,f,g⟩ := p.edge
  obtain ⟨w,z,l,m,n,o⟩ := q.edge
  have t := r.parallel ah (fun x ↦ hb (x.sample h)) a c l m f n
    (g.symm ▸ rr p.red) (o.symm ▸ rr q.red)
  rw [g,o] at t
  have i := p.red
  have j := q.red
  unfold Red at i j
  omega

end LocalSign
end Vertex
end RACatalog.S0N2.RA79.PageCover
