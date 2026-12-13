/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Bridge

/-! # Signed returns over a simultaneous red pair -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {A B : Vertex M} {b d : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

/-- The two ends are sampled together, retaining both the sign of
the edge and the side of every blue comparison with the test. -/
def JointEdge (A B : Vertex M) (b d : ℕ) :=
  ∀ F : Finset X, ∃ l ∉ F, ∃ h ∉ F, M.L l h = d ∧
    (∀ x ∈ F, (A.val x ↔ Red (M.L x l)) ∧ (Red (M.L x l) ∨ M.L x l = 7 - b)) ∧
    ∀ x ∈ F, (B.val x ↔ Red (M.L x h)) ∧ (Red (M.L x h) ∨ M.L x h = b)

theorem EndAt.jointEdge (a : A.EndAt (7 - b)) (blue : Blue b) (r : Red d) :
    ∃ B : Vertex M, B.EndAt b ∧ JointEdge A B b d := by
  classical
  choose l lo lt using a
  choose h lh ht using fun F ↦ extreme M r blue (l F) F
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨B,_,v⟩ := cluster (fun F x ↦ Red (M.L x (h F))) U
  have pick (F : Finset X) : ∃ G, F ⊆ G ∧ h G ∉ F ∧
      ∀ x ∈ F, (B x ↔ Red (M.L x (h G))) ∧ (Red (M.L x (h G)) ∨ M.L x (h G) = b) := by
    obtain ⟨G,s,u⟩ :=
      (((eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)).and (v F)).exists
    refine ⟨G,s,fun m ↦ ?_,fun x m ↦ ⟨u x m,ht G x (s m)⟩⟩
    have := ht G _ (s m)
    rw [M.L_self] at this
    unfold Blue at blue
    unfold Red at this
    omega
  have p : EndLimit M B b := by
    intro F
    obtain ⟨G,_,u⟩ := pick F
    exact ⟨_,u⟩
  refine ⟨⟨B,p.limit⟩,p,fun F ↦ ?_⟩
  obtain ⟨G,s,o,u⟩ := pick F
  exact ⟨_,fun m ↦ lo G (s m),_,o,lh G,fun x m ↦ lt G x (s m),u⟩

include free in
/-- Any simultaneous edge between nonadjacent ends can be completed
by a blue return. The middle support contains both sampled endpoints
once the tests detect their nonadjacency. -/
theorem JointEdge.bridge (j : JointEdge A B b d) (blue : Blue b) (r : Red d)
    (miss : ¬ A.Adj B) : ∃ C, Bridge A B C b d := by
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
  have cover (x) : A.val x ∨ B.val x ∨ C x := by
    obtain ⟨G,s,_,t⟩ := test {x}
    have m := Finset.mem_singleton_self x
    obtain ⟨ax,p⟩ := lt G x (s m)
    obtain ⟨bx,q⟩ := ht G x (s m)
    rw [ax,bx,t x m]
    by_contra! bad
    exact tri blue ((flip M (br blue) (p.resolve_left bad.1)).trans (bd blue))
      (step M blue (q.resolve_left bad.2.1) (hw G) bad.2.2) (wl G)
  obtain ⟨E,e⟩ := observe free (Set.toFinite ({A,B} : Set (Vertex M))) A
  obtain ⟨D,k⟩ := observe free (Set.toFinite ({A,B} : Set (Vertex M))) B
  have both (F : Finset X) : ∃ G, F ⊆ G ∧ C (l G) ∧ C (h G) := by
    let G := F ∪ E ∪ D
    have es : E ⊆ G := by intro x m; simp [G,m]
    have ds : D ⊆ G := Finset.subset_union_right
    have i := e (l G) (fun m ↦ lo G (es m)) (fun x m ↦ (lt G x (es m)).1)
    have u := k (h G) (fun m ↦ ho G (ds m)) (fun x m ↦ (ht G x (ds m)).1)
    exact ⟨G,by intro x m; simp [G,m],
      ((cover _).resolve_left (mt (i A (by simp)).mp (irreflexive free A))).resolve_left
        (mt (i B (by simp)).mp miss),
      ((cover _).resolve_left (fun z ↦ miss (((u A (by simp)).mp z).symm free))).resolve_left
        (mt (u B (by simp)).mp (irreflexive free B))⟩
  refine ⟨⟨C,lim⟩,miss,cover,fun F ↦ ?_,fun F ↦ ?_,?_,fun F ↦ ?_⟩
  · obtain ⟨G,s,p,q⟩ := both F
    exact ⟨_,fun m ↦ lo G (s m),⟨p,_,q,lh G⟩,fun x m ↦ (lt G x (s m)).1⟩
  · obtain ⟨G,s,p,q⟩ := both F
    exact ⟨_,fun m ↦ ho G (s m),⟨q,_,p,rev r (lh G)⟩,fun x m ↦ (ht G x (s m)).1⟩
  · intro u v bu cu av cv vu
    obtain ⟨G,s,_,t⟩ := test {u,v}
    have m : u ∈ ({u,v} : Finset X) := by simp
    have n : v ∈ ({u,v} : Finset X) := by simp
    obtain ⟨p,q⟩ := ht G u (s m)
    obtain ⟨i,k⟩ := lt G v (s n)
    have uw := step M blue (q.resolve_left (mt p.mpr bu)) (hw G) (mt (t u m).mpr cu)
    exact tri blue ((flip M (br blue) (k.resolve_left (mt i.mpr av))).trans (bd blue))
      (step M blue vu uw (mt (t v n).mpr cv)) (wl G)
  obtain ⟨G,s,o,t⟩ := test F
  exact ⟨_,fun m ↦ lo G (s m),_,fun m ↦ ho G (s m),_,o,lh G,hw G,wl G,
    fun x m ↦ ⟨(lt G x (s m)).1,(ht G x (s m)).1,t x m⟩⟩

include free in
theorem EndAt.bridge (a : A.EndAt (7 - b)) (blue : Blue b) (r : Red d)
    (no : ∀ B : Vertex M, B.EndAt b → ¬ A.Adj B) :
    ∃ B C : Vertex M, B.EndAt b ∧ Bridge A B C b d := by
  obtain ⟨B,p,j⟩ := a.jointEdge blue r
  obtain ⟨C,c⟩ := j.bridge free blue r (no _ p)
  exact ⟨B,C,p,c⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
