/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndInternal

/-! # Simultaneous signed returns retaining both extreme comparisons -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {A B C D H : Vertex M} {b d : ℕ}

/-- A return with both end tests, a prescribed red sign and a single
limiting support for the middle points. -/
structure EndReturn (A B C : Vertex M) (b d : ℕ) : Prop where
  blue : Blue b
  red : Red d
  sample : ∀ F : Finset X, ∃ l ∉ F, ∃ h ∉ F, ∃ w ∉ F,
    M.L l h = d ∧ M.L h w = b ∧ M.L w l = b ∧
    (∀ x ∈ F, (A.val x ↔ Red (M.L x l)) ∧ (Red (M.L x l) ∨ M.L x l = 7 - b)) ∧
    (∀ x ∈ F, (B.val x ↔ Red (M.L x h)) ∧ (Red (M.L x h) ∨ M.L x h = b)) ∧
    ∀ x ∈ F, C.val x ↔ Red (M.L x w)

theorem JointEdge.complete (j : JointEdge A B b d) (blue : Blue b) (r : Red d) :
    ∃ C, EndReturn A B C b d := by
  classical
  choose l lo h ho lh lt ht using j
  choose w hw wl using fun F ↦ middle M blue (reverseRed M ((lh F).symm ▸ r))
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨C,_,z⟩ := cluster (fun F x ↦ Red (M.L x (w F))) U
  have test (F : Finset X) : ∃ G, F ⊆ G ∧ w G ∉ F ∧
      ∀ x ∈ F, C x ↔ Red (M.L x (w G)) := by
    obtain ⟨G,s,u⟩ :=
      (((eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)).and (z F)).exists
    refine ⟨G,s,fun m ↦ ?_,u⟩
    have := (lt G _ (s m)).2
    rw [wl G] at this
    unfold Red at this
    unfold Blue at blue
    omega
  have lim : Limit M C := by
    intro F
    obtain ⟨G,_,u⟩ := test F
    exact ⟨_,u⟩
  refine ⟨⟨C,lim⟩,blue,r,fun F ↦ ?_⟩
  obtain ⟨G,s,o,t⟩ := test F
  exact ⟨_,fun m ↦ lo G (s m),_,fun m ↦ ho G (s m),_,o,lh G,hw G,wl G,
    fun x m ↦ lt G x (s m),fun x m ↦ ht G x (s m),t⟩

namespace EndReturn
variable (m : EndReturn A B C b d)
include m

theorem leftEnd : A.EndAt (7 - b) := by
  intro F
  obtain ⟨l,o,_,_,_,_,_,_,_,p,_⟩ := m.sample F
  exact ⟨l,o,p⟩

theorem rightEnd : B.EndAt b := by
  intro F
  obtain ⟨_,_,h,o,_,_,_,_,_,_,p,_⟩ := m.sample F
  exact ⟨h,o,p⟩

theorem reverse : EndReturn B A C (7 - b) (3 - d) := by
  refine ⟨br m.blue,rr m.red,fun F ↦ ?_⟩
  obtain ⟨l,o,h,u,w,v,q,s,t,f,g,e⟩ := m.sample F
  exact ⟨h,u,l,o,w,v,rev m.red q,flip M m.blue t,flip M m.blue s,by rwa [bd m.blue],f,e⟩

theorem cover (x : X) : A.val x ∨ B.val x ∨ C.val x := by
  classical
  obtain ⟨_,_,_,_,_,_,_,hw,wl,p,q,t⟩ := m.sample {x}
  have i := Finset.mem_singleton_self x
  obtain ⟨ax,u⟩ := p x i
  obtain ⟨bx,v⟩ := q x i
  rw [ax,bx,t x i]
  by_contra! bad
  exact tri m.blue ((flip M (br m.blue) (u.resolve_left bad.1)).trans (bd m.blue))
    (step M m.blue (v.resolve_left bad.2.1) hw bad.2.2) wl

theorem order {u v : X} (bu : ¬ B.val u) (cu : ¬ C.val u) (av : ¬ A.val v)
    (cv : ¬ C.val v) : M.L v u ≠ b := by
  classical
  intro vu
  obtain ⟨_,_,_,_,_,_,_,hw,wl,f,g,t⟩ := m.sample {u,v}
  have i : u ∈ ({u,v} : Finset X) := by simp
  have j : v ∈ ({u,v} : Finset X) := by simp
  obtain ⟨p,q⟩ := g u i
  obtain ⟨s,k⟩ := f v j
  have uw := step M m.blue (q.resolve_left (mt p.mpr bu)) hw (mt (t u i).mpr cu)
  exact tri m.blue ((flip M (br m.blue) (k.resolve_left (mt s.mpr av))).trans (bd m.blue))
    (step M m.blue vu uw (mt (t v j).mpr cv)) wl

theorem symm (all : EndReflection M) : A.Adj B ↔ B.Adj A :=
  EndLimit.symmetry m.rightEnd all m.blue m.leftEnd (br m.blue)

theorem common (all : EndAgreement M) (da : D.Adj A) (db : D.Adj B) :
    EndInside A D (7 - b) d := by
  classical
  obtain ⟨E,e⟩ := From.forceEnd da all.reflect (br m.blue)
  obtain ⟨G,g⟩ := From.forceEnd db all.reflect m.blue
  intro F
  obtain ⟨l,o,h,u,_,_,q,_,_,p,t,_⟩ := m.sample (F ∪ E ∪ G)
  have dl := e l (fun z ↦ o (by simp [z])) (fun x z ↦ p x (by simp [z]))
  have dh := g h (fun z ↦ u (by simp [z])) (fun x z ↦ t x (by simp [z]))
  exact ⟨l,fun z ↦ o (by simp [z]),⟨dl,h,dh,q⟩,fun x z ↦ (p x (by simp [z])).1,
    fun x z ↦ (p x (by simp [z])).2⟩

/-- For nonadjacent ends the cover puts both extreme samples in C.
This proves contact with each end at once. -/
theorem contacts (all : EndAgreement M) (miss : ¬ A.Adj B) : C.Adj A ∧ C.Adj B := by
  have ca : EndFrom M A.val C.val (7 - b) := by
    classical
    obtain ⟨E,e⟩ := (forcesNotOfNotFrom (noSelf A)).both (forcesNotOfNotFrom miss)
    intro F
    obtain ⟨l,o,_,_,_,_,_,_,_,p,_⟩ := m.sample (E ∪ F)
    obtain ⟨u,v⟩ := e l (fun z ↦ o (by simp [z])) (fun x z ↦ (p x (by simp [z])).1)
    exact ⟨l,fun z ↦ o (by simp [z]),((m.cover l).resolve_left u).resolve_left v,
      fun x z ↦ (p x (by simp [z])).1,fun x z ↦ (p x (by simp [z])).2⟩
  have cb : EndFrom M B.val C.val b := by
    classical
    obtain ⟨E,e⟩ := (forcesNotOfNotFrom (noSelf B)).both
      (forcesNotOfNotFrom (mt (m.symm all.reflect).mpr miss))
    intro F
    obtain ⟨_,_,h,o,_,_,_,_,_,_,p,_⟩ := m.sample (E ∪ F)
    obtain ⟨u,v⟩ := e h (fun z ↦ o (by simp [z])) (fun x z ↦ (p x (by simp [z])).1)
    exact ⟨h,fun z ↦ o (by simp [z]),((m.cover h).resolve_left v).resolve_left u,
      fun x z ↦ (p x (by simp [z])).1,fun x z ↦ (p x (by simp [z])).2⟩
  exact ⟨(ca.force all).fromLimit C.property,(cb.force all).fromLimit C.property⟩

end EndReturn
end RACatalog.S0N2.RA79.PageCover.Vertex
