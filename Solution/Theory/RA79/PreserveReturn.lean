/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndReturn

/-! # Returns preserving an extreme sample -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {A B C : Vertex M} {D : X → Prop} {b d : ℕ}

/-- The other two coordinates of a return over the given low point. -/
def Vertex.ReturnOver (B C : Vertex M) (b d : ℕ) (F : Finset X) (l : X) :=
  ∃ h ∉ F, ∃ w ∉ F, M.L l h = d ∧ M.L h w = b ∧ M.L w l = b ∧
    (∀ x ∈ F, (B.val x ↔ Red (M.L x h)) ∧ (Red (M.L x h) ∨ M.L x h = b)) ∧
    ∀ x ∈ F, C.val x ↔ Red (M.L x w)

theorem Vertex.ReturnOver.mono {F G : Finset X} {l : X}
    (p : ReturnOver B C b d G l) (s : F ⊆ G) : ReturnOver B C b d F l := by
  obtain ⟨h,u,w,v,q,r,t,f,g⟩ := p
  exact ⟨h,fun i ↦ u (s i),w,fun i ↦ v (s i),q,r,t,fun x i ↦ f x (s i),fun x i ↦ g x (s i)⟩

/-- Extend an extreme sample with a signed return. Earlier constraints
can be retained on a larger test, allowing the construction to be iterated. -/
theorem Samples.withReturn {P : Finset X → X → Prop}
    (a : Samples M A.val D (fun F l ↦ (∀ x ∈ F, Red (M.L x l) ∨ M.L x l = 7 - b) ∧ P F l))
    (blue : Blue b) (r : Red d) :
    ∃ B C : Vertex M, Vertex.EndReturn A B C b d ∧
      Samples M A.val D (fun F l ↦ (∀ x ∈ F, Red (M.L x l) ∨ M.L x l = 7 - b) ∧
        Vertex.ReturnOver B C b d F l ∧ ∃ G, F ⊆ G ∧ P G l) := by
  classical
  choose l lo ld lt lp using a
  choose h lh ht using fun F ↦ extreme M r blue (l F) F
  choose w hw wl using fun F ↦ middle M blue (reverseRed M ((lh F).symm ▸ r))
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨B,_,v⟩ := cluster (fun F x ↦ Red (M.L x (h F))) U
  obtain ⟨C,_,z⟩ := cluster (fun F x ↦ Red (M.L x (w F))) U
  have pick (F : Finset X) : ∃ G, F ⊆ G ∧ h G ∉ F ∧ w G ∉ F ∧
      (∀ x ∈ F, (B x ↔ Red (M.L x (h G))) ∧ (Red (M.L x (h G)) ∨ M.L x (h G) = b)) ∧
      ∀ x ∈ F, C x ↔ Red (M.L x (w G)) := by
    obtain ⟨G,s,u,t⟩ :=
      (((eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)).and ((v F).and (z F))).exists
    refine ⟨G,s,fun m ↦ ?_,fun m ↦ ?_,fun x m ↦ ⟨u x m,ht G x (s m)⟩,t⟩
    · have := ht G _ (s m)
      rw [M.L_self] at this
      unfold Red at this
      unfold Blue at blue
      omega
    have := (lp G).1 _ (s m)
    rw [wl G] at this
    unfold Red at this
    unfold Blue at blue
    omega
  have e : EndLimit M B b := by
    intro F
    obtain ⟨G,_,o,_,u,_⟩ := pick F
    exact ⟨_,o,u⟩
  have c : Limit M C := by
    intro F
    obtain ⟨G,_,_,o,_,u⟩ := pick F
    exact ⟨_,o,u⟩
  refine ⟨⟨B,e.limit⟩,⟨C,c⟩,⟨blue,r,fun F ↦ ?_⟩,fun F ↦ ?_⟩
  · obtain ⟨G,s,u,o,p,t⟩ := pick F
    exact ⟨_,fun m ↦ lo G (s m),_,u,_,o,lh G,hw G,wl G,
      fun x m ↦ ⟨lt G x (s m),(lp G).1 x (s m)⟩,p,t⟩
  obtain ⟨G,s,u,o,p,t⟩ := pick F
  exact ⟨_,fun m ↦ lo G (s m),ld G,fun x m ↦ lt G x (s m),fun x m ↦ (lp G).1 x (s m),
    ⟨_,u,_,o,lh G,hw G,wl G,p,t⟩,G,s,(lp G).2⟩

theorem EndFrom.withReturn (a : EndFrom M A.val D (7 - b)) (blue : Blue b) (r : Red d) :
    ∃ B C : Vertex M, Vertex.EndReturn A B C b d ∧
      Samples M A.val D (fun F l ↦ (∀ x ∈ F, Red (M.L x l) ∨ M.L x l = 7 - b) ∧
        Vertex.ReturnOver B C b d F l) := by
  have a' : Samples M A.val D (fun F l ↦ (∀ x ∈ F, Red (M.L x l) ∨ M.L x l = 7 - b) ∧ True) := by
    intro F
    obtain ⟨l,o,u,p,t⟩ := a F
    exact ⟨l,o,u,p,t,trivial⟩
  obtain ⟨B,C,m,s⟩ := a'.withReturn blue r
  refine ⟨B,C,m,fun F ↦ ?_⟩
  obtain ⟨l,o,u,p,t,q,_⟩ := s F
  exact ⟨l,o,u,p,t,q⟩

/-- Both red signs can be realized over the very same extreme sample. -/
theorem EndFrom.bothReturns (a : EndFrom M A.val D (7 - b)) (blue : Blue b) (r : Red d) :
    ∃ B C B' C' : Vertex M, Vertex.EndReturn A B C b d ∧ Vertex.EndReturn A B' C' b (3 - d) ∧
      Samples M A.val D (fun F l ↦ (∀ x ∈ F, Red (M.L x l) ∨ M.L x l = 7 - b) ∧
        Vertex.ReturnOver B C b d F l ∧ Vertex.ReturnOver B' C' b (3 - d) F l) := by
  obtain ⟨B,C,m,s⟩ := a.withReturn blue r
  obtain ⟨B',C',m',s'⟩ := s.withReturn blue (rr r)
  refine ⟨B,C,B',C',m,m',fun F ↦ ?_⟩
  obtain ⟨l,o,u,p,t,q,G,i,v⟩ := s' F
  exact ⟨l,o,u,p,t,v.mono i,q⟩

end RACatalog.S0N2.RA79.PageCover
