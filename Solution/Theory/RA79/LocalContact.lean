/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndPositive
public import Solution.Theory.RA79.ManyRoots

/-! # Recovering the reverse implication locally -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X : Type*} {M : code.Rep X} {P Q R : X → Prop} {b : ℕ}

theorem endForcesOfNoMiss (no : ¬ EndFrom M P (fun x ↦ ¬ Q x) b) :
    EndForces M P Q b := by
  by_contra h
  unfold EndForces at h
  push Not at h
  apply no
  intro F
  obtain ⟨x,o,t,n⟩ := h F
  exact ⟨x,o,n,fun u m ↦ (t u m).1,fun u m ↦ (t u m).2⟩

theorem forcesOfNoMiss (no : ¬ From M P (fun x ↦ ¬ Q x)) : Forces M P Q := by
  by_contra h
  unfold Forces at h
  push Not at h
  apply no
  intro F
  obtain ⟨x,o,t,n⟩ := h F
  exact ⟨x,o,n,t⟩

/-- A common old point roots the half-graph directly, with no extension. -/
theorem From.sharedRoot (a : From M P Q) (s : From M Q (fun x ↦ ¬ P x))
    {u : X} (p : P u) (q : Q u) : AnchoredHalf M := by
  classical
  have keep {D E : X → Prop} (h : From M D E) (v : D u) :
      Samples M D E (fun _ z ↦ Red (M.L z u)) := by
    intro F
    obtain ⟨z,o,t,g⟩ := h (insert u F)
    exact ⟨z,fun m ↦ o (by simp [m]),t,fun x m ↦ g x (by simp [m]),
      reverseRed M ((g u (by simp)).mp v)⟩
  obtain ⟨x,y,r,k,c,d,_,_,o,t,_⟩ := (keep a p).asymmetric (keep s q)
  exact ⟨u,x,y,r,k,⟨⟨c,o.first,fun i j h ↦ (o.chains i j h).1⟩,
    ⟨d,o.second,fun i j h ↦ (o.chains i j h).2⟩,o.red,o.blue,o.early,o.late⟩,t⟩

theorem From.meetTest (a : From M P Q) (e : Forces M P R) :
    From M P (fun x ↦ Q x ∧ R x) := by
  classical
  obtain ⟨E,f⟩ := e
  intro F
  obtain ⟨x,o,u,q⟩ := a (F ∪ E)
  exact ⟨x,fun m ↦ o (by simp [m]),⟨u,f x (fun m ↦ o (by simp [m]))
    (fun t m ↦ q t (by simp [m]))⟩,fun t m ↦ q t (by simp [m])⟩

/-- Contacts from this end to arbitrary supports have a converse test. -/
def ReflectsAt (M : code.Rep X) (P : X → Prop) (b : ℕ) :=
  ∀ {Q}, EndFrom M P Q b → Forces M Q P

theorem From.forcesOfShared (a : From M P Q) (s : ¬ RootInExtension M)
    (p : ∃ x, P x ∧ Q x) : Forces M Q P := by
  apply forcesOfNoMiss
  intro m
  obtain ⟨x,i,j⟩ := p
  exact s (AnchoredHalf.extension (a.sharedRoot m i j))

theorem EndReflection.shared (h : EndReflection M) (a : EndFrom M P Q b)
    (p : ∃ x, P x ∧ Q x) : Forces M Q P := by
  rcases h.localRule with s|s
  · exact a.force s
  exact a.fromSupport.forcesOfShared s p

theorem From.forcesOfOften (a : From M P Q) (s : ¬ ManyRootExtension M)
    (p : SharedOften P Q) : Forces M Q P :=
  forcesOfNoMiss fun m ↦ s (a.manyShared m p)

theorem From.often (a : From M R (fun x ↦ P x ∧ Q x)) : SharedOften P Q := by
  intro F
  obtain ⟨x,o,p,_⟩ := a F
  exact ⟨x,o,p⟩

theorem reflectsOfCover (s : ¬ ManyRootExtension M)
    (cover : ∀ x, P x ∨ Q x ∨ R x) (q : Limit M Q) (r : Limit M R)
    (l : EndForces M P Q b) (t : EndForces M P R b) : ReflectsAt M P b := by
  classical
  intro D a
  apply forcesOfNoMiss
  intro u
  have no : ¬ From M D (fun x ↦ ¬ P x ∧ Q x) :=
    fun f ↦ s (manySuccessors (a.meet l).fromSupport f q)
  obtain ⟨F,f⟩ := forcesNotOfNotFrom no
  apply s (manySuccessors (a.meet t).fromSupport _ r)
  intro G
  obtain ⟨x,o,n,v⟩ := u (F ∪ G)
  have m := f x (fun z ↦ o (by simp [z])) (fun y z ↦ v y (by simp [z]))
  exact ⟨x,fun z ↦ o (by simp [z]),⟨n,((cover x).resolve_left n).resolve_left
    (fun g ↦ m ⟨n,g⟩)⟩,fun y z ↦ v y (by simp [z])⟩

theorem EndReflection.atCentre (h : EndReflection M)
    (cover : ∀ x, P x ∨ Q x ∨ R x) (q : Limit M Q) (r : Limit M R)
    (l : EndForces M P Q b) (t : EndForces M P R b) : ReflectsAt M P b := by
  rcases h.localRule with s|s
  · exact fun a ↦ a.force s
  exact reflectsOfCover (fun h ↦ s h.single) cover q r l t

theorem EndReflection.testAt (all : EndReflection M) (k : Blue b) (a : EndLimit M P b)
    (p : EndFrom M P Q b → Forces M Q P) :
    Forces M Q (fun x ↦ P x ↔ From M Q P) := by
  by_cases h : From M Q P
  · obtain ⟨F,f⟩ := p ((h.forceEnd all k).sample a)
    exact ⟨F,fun z o t ↦ iff_of_true (f z o t) h⟩
  obtain ⟨F,f⟩ := forcesNotOfNotFrom h
  exact ⟨F,fun z o t ↦ iff_of_false (f z o t) h⟩

theorem EndReflection.test (all : EndReflection M) (k : Blue b)
    (p : EndFrom M P Q b → From M Q P) :
    EndForces M P (fun y ↦ Q y ↔ From M Q P) b := by
  by_cases h : From M Q P
  · obtain ⟨F,f⟩ := h.forceEnd all k
    exact ⟨F,fun z o t ↦ iff_of_true (f z o t) h⟩
  have n : EndForces M P (fun y ↦ ¬ Q y) b := by
    apply endForcesOfNoMiss
    simpa using mt p h
  obtain ⟨F,f⟩ := n
  exact ⟨F,fun z o t ↦ iff_of_false (f z o t) h⟩

theorem EndReflection.testEnds (all : EndReflection M) (k : Blue b) (P : X → Prop)
    {c : ℕ} (l : Blue c) (q : EndLimit M Q c) :
    EndForces M P (fun y ↦ Q y ↔ From M Q P) b :=
  all.test k fun h ↦ ((h.fromSupport.forceEnd all l).sample q).fromSupport

end RACatalog.S0N2.RA79.PageCover
