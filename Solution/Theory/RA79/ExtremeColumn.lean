/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ForcedLater

/-! # A limiting column on the first side of an asymmetric pair -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion Filter PageCover
variable {X : Type*} {M : code.Rep X} {A B : X → Prop} {b c : ℕ}

variable {f : X → ℕ}

theorem FirstColumn.outside (a : FirstColumn M A B f c) {x} (n : ¬ A x) : Blue (f x) := by
  classical
  obtain ⟨z,o,_,t,_,g⟩ := a {x}
  have nz : M.L x z ≠ 0 := fun e ↦ o (by rw [← (M.eq_zero_iff _ _).mp e]; simp)
  have nr := mt (t x (by simp)).mpr n
  have k : M.L x z < 5 := M.lt _ _
  rw [← g x (by simp)]
  unfold Red at nr
  unfold Blue
  omega

theorem FirstColumn.direction (a : FirstColumn M A B f c)
    (s : EndFrom M B (fun z ↦ ¬ A z) b) (nm : ¬ MixedHalf M) : c = b := by
  obtain ⟨x,y,r,l,i,j,_,_,h,t,u⟩ := Samples.asymmetric a s
  have e := (t 1).1.2 _ (u 0 1 (by decide)).1.1
  have v := (t 1).2 _ (u 0 1 (by decide)).2.2
  rw [(h.chains 0 1 (by decide)).1,(t 0).1.1] at e
  rw [(h.chains 0 1 (by decide)).2] at v
  have ij : i = j := by_contra fun ne ↦ nm ⟨x,y,r,l,i,j,h,ne⟩
  have := h.second
  unfold Red at v
  omega

/-- An earlier extreme sample lies inside the second support, and
ordinary samples of that support can miss the first. -/
def EarlierExtreme (M : code.Rep X) (A : X → Prop) (b : ℕ) :=
  ∃ W, EndFrom M A W b ∧ From M W (fun x ↦ ¬ A x)

/-- If the two chains and the blue cross comparisons all agree,
take reverse midpoints. They sample a third support that contains
the old extreme samples. The midpoints themselves miss B. -/
theorem FirstColumn.rotateOften (a : FirstColumn M A B f b) (k : Blue b)
    (s : EndFrom M B (fun z ↦ ¬ A z ∧ f z = 7 - b) b)
    (dis : ¬ SharedOften A B) : EarlierExtreme M B b := by
  classical
  obtain ⟨E,avoid⟩ := not_forall.mp dis
  let T (t : X) := ¬ B t ∧ f t = 7 - b
  have make (F : Finset X) : ∃ w ∉ F, ¬ B w ∧ ∀ t ∈ F, T t → Red (M.L t w) := by
    obtain ⟨x,_,bx,_,fx,old⟩ := a F
    obtain ⟨y,_,⟨_,fy⟩,v,g⟩ := s (insert x (F ∪ E))
    obtain ⟨w,yw,wx⟩ := middle M k (reverseRed M ((v x (by simp)).mp bx))
    have fresh : w ∉ F ∪ E := by
      intro h
      have := g w (by simp [h])
      rw [flip M k yw] at this
      unfold Red at this
      omega
    have aw : A w := by
      obtain ⟨z,_,_,u,_,p⟩ := a {w,x,y}
      have xz := (p x (by simp)).trans fx
      have zy := (flip M (br k) ((p y (by simp)).trans fy)).trans (bd k)
      exact (u w (by simp)).mpr (diagonal M k wx xz zy yw)
    refine ⟨w,fun m ↦ fresh (Finset.mem_union_left _ m),
      fun bw ↦ avoid ⟨w,fun m ↦ fresh (Finset.mem_union_right _ m),aw,bw⟩,fun t m ht ↦ ?_⟩
    have ty := (g t (by simp [m])).resolve_left (mt (v t (by simp [m])).mpr ht.1)
    have xt := (flip M (br k) ((old t m).trans ht.2)).trans (bd k)
    exact diagonal M k ty yw wx xt
  choose w o n g using make
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨W,_,u⟩ := cluster (fun F t ↦ Red (M.L t (w F))) U
  have old (F : Finset X) : ∃ G, F ⊆ G ∧ ∀ t ∈ F, W t ↔ Red (M.L t (w G)) :=
    (((eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)).and (u F)).exists
  have tw (z) (p : T z) : W z := by
    obtain ⟨G,m,t⟩ := old {z}
    exact (t z (by simp)).mpr (g G z (m (by simp)) p)
  refine ⟨W,?_,fun F ↦ ?_⟩
  · have l : Limit M B := s.fromSupport.limit
    obtain ⟨E,e⟩ := forcesNotOfNotFrom (Vertex.noSelf (⟨B,l⟩ : Vertex M))
    intro F
    obtain ⟨y,o,⟨_,fy⟩,t,h⟩ := s (F ∪ E)
    have by' := e y (fun m ↦ o (by simp [m])) (fun z m ↦ t z (by simp [m]))
    exact ⟨y,fun m ↦ o (by simp [m]),tw y ⟨by',fy⟩,fun z m ↦ t z (by simp [m]),
      fun z m ↦ h z (by simp [m])⟩
  obtain ⟨G,m,t⟩ := old F
  exact ⟨w G,fun i ↦ o G (m i),n G,t⟩

theorem FirstColumn.rotate (a : FirstColumn M A B f b) (k : Blue b)
    (s : EndFrom M B (fun z ↦ ¬ A z ∧ f z = 7 - b) b)
    (dis : ∀ x, A x → ¬ B x) : EarlierExtreme M B b := by
  apply a.rotateOften k s
  intro h
  obtain ⟨z,_,i,j⟩ := h ∅
  exact dis z i j

end RACatalog.S0N2.RA79
