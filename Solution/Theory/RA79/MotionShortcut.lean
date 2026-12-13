/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Motion

/-! # Five centred steps give a directed shortcut -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C D E F W U V T L : Vertex M}
  {G : EndDiagram M} {b d : ℕ}

theorem Motion.shortcut (p : Motion G d b A B W) (q : Motion G d (7 - b) B C U)
    (r : Motion G d b C D V) (t : Motion G d (7 - b) D E T) (l : Motion G d b E F L)
    (all : EndReflection M) (four : U.Adj E ∧ ¬ B.Adj F)
    (sgn : ∀ x, W.val x → U.val x → q.p.Test (fun u ↦ M.L x u = 3 - d)) :
    Directed G d A F := by
  classical
  obtain ⟨ue,bf⟩ := four
  have df := t.chord (by rwa [bd p.p.blue] : Motion G d (7 - (7 - b)) E F L) all
  have fd := t.dir.prev all l.p.j (df.endSymm all t.p.i l.p.j)
    (l.p.edge.endSymm all l.p.i l.p.j)
  have cf := r.dir.join fd all
  refine p.parallel all l.p.right ?_ bf
  by_contra af
  have a := p.p.i
  have b' := q.p.i
  have c := r.p.i
  have h := t.p.i
  have i := l.p.i
  have j := l.p.j
  obtain ⟨g,o,_,w⟩ := G.sample {D,E,F} (by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro x (rfl|rfl|rfl) <;> assumption)
  obtain ⟨f,_,obs,test⟩ := sampleEnds all (Set.toFinite ({A,B,C,E} : Set (Vertex M))) (by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro x (rfl|rfl|rfl|rfl) <;> assumption) F j {g D,g E}
  have miss (H : Vertex M) (m : H ∈ ({A,B,C,E} : Set (Vertex M))) (k : H.IsEnd)
      (n : ¬ H.Adj F) : ¬ H.val f := fun y ↦ n (((obs H m).mp y).endSymm all j k)
  have nb := miss B (by simp) b' bf
  obtain ⟨_,pr⟩ := p.p.ret
  obtain ⟨_,qr⟩ := q.p.ret
  have wf := ((pr.cover f).resolve_left (miss A (by simp) a af)).resolve_left nb
  have uf := ((qr.cover f).resolve_left nb).resolve_left (miss C (by simp) c cf)
  obtain ⟨S,s⟩ := sgn f wf uf
  have ef := (obs E (by simp)).mpr (l.p.edge.endSymm all i j)
  have xf := (test (g D) (by simp)).mp ((o D (by simp) F (by simp)).mpr df)
  have yf := (test (g E) (by simp)).mp ((o E (by simp) F (by simp)).mpr l.p.edge)
  have red := t.dir.red
  have fx := (rev (rr red) (cyc red ((w D (by simp) E (by simp)).trans t.dir.sign)
    xf yf).1).trans (rd red)
  obtain ⟨e,_,eu,v,_⟩ := (From.forceEnd ue all t.p.blue).sample t.p.right {g D,f}
  have xe := (v (g D) (by simp)).mp ((o D (by simp) E (by simp)).mpr t.p.edge)
  have fe := (v f (by simp)).mp ef
  have eq := (cyc red fx fe xe).1
  obtain ⟨u,m⟩ := q.p.marker all (insert e S)
  have fu := s u (m.restrict (Finset.subset_insert _ _))
  have eu' := (m.exactOn e (by simp)).mp eu
  have ne := (cyc (rr red) fu fe (reverseRed M eu')).1
  unfold Red at red
  omega

end RACatalog.S0N2.RA79.PageCover.Vertex
