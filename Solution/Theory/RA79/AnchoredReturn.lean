/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ContactTests

/-! # Taking a limit of returns with one end fixed -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {A B C D Q : X → Prop} {b : ℕ} {h : X}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

/-- For b = 3 we fix h and take a limit of h < w < l as l tends
to the low end A. For b = 4 we reverse the blue order. -/
def Anchored (M : code.Rep X) (b : ℕ) (A : X → Prop) (h : X) (D : X → Prop) :=
  ∀ F : Finset X, ∃ l w, w ∉ F ∧ Red (M.L h l) ∧ M.L h w = b ∧ M.L w l = b ∧
    ∀ t ∈ F, (A t ↔ Red (M.L t l)) ∧ (Red (M.L t l) ∨ M.L t l = 7 - b) ∧
      (D t ↔ Red (M.L t w))

theorem Anchored.limit (p : Anchored M b A h D) : Limit M D := by
  intro F
  obtain ⟨_,w,o,_,_,_,e⟩ := p F
  exact ⟨w,o,fun t m ↦ (e t m).2.2⟩

theorem Anchored.omit (p : Anchored M b A h D) (blue : Blue b) : ¬ D h := by
  obtain ⟨_,_,_,_,up,_,e⟩ := p {h}
  exact fun m ↦ rb ((e h (by simp)).2.2.mp m) blue up

theorem Anchored.below (p : Anchored M b A h D) (blue : Blue b) {x : X}
    (ax : ¬ A x) (u : M.L x h = b) : D x := by
  obtain ⟨l,w,_,_,up,down,e⟩ := p {x}
  obtain ⟨r,s,t⟩ := e x (by simp)
  by_contra n
  have nr := mt r.mpr ax
  have lw := step M blue u up (mt t.mpr n)
  have v := (step M blue lw down nr).symm.trans (s.resolve_left nr)
  unfold Blue at blue
  omega

theorem Anchored.sees (p : Anchored M b A h D) (blue : Blue b)
    (q : EndLimit M Q (7 - b)) (qa : ¬ From M Q A) (qh : ¬ Q h) : From M Q D := by
  classical
  obtain ⟨E,t⟩ := not_forall.mp qa
  intro F
  obtain ⟨x,o,g⟩ := q (insert h (E ∪ F))
  have ax : ¬ A x := fun a ↦ t ⟨x,fun m ↦ o (by simp [m]),a,fun y m ↦ (g y (by simp [m])).1⟩
  obtain ⟨m,s⟩ := g h (by simp)
  have u := (flip M (br blue) (s.resolve_left (mt m.mpr qh))).trans (bd blue)
  exact ⟨x,fun m ↦ o (by simp [m]),p.below blue ax u,fun y m ↦ (g y (by simp [m])).1⟩

include free in
theorem Anchored.notEnd (p : Anchored M b A h D) (blue : Blue b) (da : ¬ From M D A) :
    ¬ EndLimit M D (7 - b) := fun d ↦ p.limit.noLoop free (p.sees blue d da (p.omit blue))

theorem EndLimit.anchor (blue : Blue b) (a : EndLimit M A (7 - b)) (ah : A h) :
    ∃ D, Anchored M b A h D := by
  classical
  have pick (F : Finset X) :
      ∃ l w, w ∉ F ∧ Red (M.L h l) ∧ M.L h w = b ∧ M.L w l = b ∧
        ∀ t ∈ F, (A t ↔ Red (M.L t l)) ∧ (Red (M.L t l) ∨ M.L t l = 7 - b) := by
    obtain ⟨l,_,g⟩ := a (insert h F)
    have r := (g h (by simp)).1.mp ah
    obtain ⟨w,u,v⟩ := middle M blue r
    refine ⟨l,w,?_,r,u,v,fun t m ↦ g t (Finset.mem_insert_of_mem m)⟩
    intro m
    have t := (g w (Finset.mem_insert_of_mem m)).2
    rw [v] at t
    unfold Blue at blue
    unfold Red at t
    omega
  choose l w o r u v g using pick
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨D,_,e⟩ := cluster (fun F t ↦ Red (M.L t (w F))) U
  refine ⟨D,fun F ↦ ?_⟩
  have sub : ∀ᶠ G in (U : Filter (Finset X)), F ⊆ G :=
    (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
  obtain ⟨G,s,t⟩ := (sub.and (e F)).exists
  exact ⟨_,_,fun m ↦ o G (s m),r G,u G,v G,fun x m ↦
    ⟨(g G x (s m)).1,(g G x (s m)).2,t x m⟩⟩

/-- Take the outer limit as the previously fixed point tends to B. -/
def IteratedReturn (M : code.Rep X) (b : ℕ) (A B C : X → Prop) :=
  ∀ F : Finset X, ∃ h ∉ F, ∃ D, A h ∧ Anchored M b A h D ∧ ∀ t ∈ F,
    (B t ↔ Red (M.L t h)) ∧ (Red (M.L t h) ∨ M.L t h = b) ∧ (C t ↔ D t)

include free in
theorem iteratedReturn (blue : Blue b) (a : EndLimit M A (7 - b)) (l : EndLimit M B b)
    (ab : From M A B) : ∃ C, IteratedReturn M b A B C := by
  classical
  obtain ⟨E,t⟩ := ab.reciprocal free (fun _ m ↦ m)
  choose h o g using fun F ↦ l (E ∪ F)
  have ah (F) := t (h F) (fun m ↦ o F (Finset.mem_union_left _ m))
    (fun x m ↦ (g F x (Finset.mem_union_left _ m)).1)
  choose D d using fun F ↦ a.anchor blue (ah F)
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨C,_,e⟩ := cluster D U
  refine ⟨C,fun F ↦ ?_⟩
  have sub : ∀ᶠ G in (U : Filter (Finset X)), F ⊆ G :=
    (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
  obtain ⟨G,s,u⟩ := (sub.and (e F)).exists
  have z := fun x (m : x ∈ F) ↦ g G x (Finset.mem_union_right _ (s m))
  exact ⟨_,fun m ↦ o G (Finset.mem_union_right _ (s m)),_,ah G,d G,
    fun x m ↦ ⟨(z x m).1,(z x m).2,u x m⟩⟩

theorem IteratedReturn.limit (r : IteratedReturn M b A B C) : Limit M C := by
  intro F
  obtain ⟨_,_,_,_,d,s⟩ := r F
  obtain ⟨w,o,t⟩ := d.limit F
  exact ⟨w,o,fun x m ↦ (s x m).2.2.trans (t x m)⟩

end RACatalog.S0N2.RA79.PageCover
