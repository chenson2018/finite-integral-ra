/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.RootOrMixed

/-! # The second chain can be extreme in the mixed alternative -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Deletion PageCover PageCover.Vertex
variable {X : Type*} {M : code.Rep X} {A B C : Vertex M} {b d : ℕ}

/-- The support of each chain, both directions and the blue cross
label are fixed before prescribing additional finite tests. -/
def ExtremeMixed (M : code.Rep X) :=
  ∃ A B b l, Blue b ∧ Blue l ∧ (∀ z, A z → ¬ B z) ∧
    ∀ extra : Finset X → Finset X, (∀ F, F ⊆ extra F) →
    ∃ (x y : ℕ → X) (a : ℕ) (F G : ℕ → Finset X),
      OrderedHalfGraph M x y a l (7 - b) b ∧
      (∀ i j, i < j → (x i ∈ F j ∧ y i ∈ F j) ∧ x i ∈ G j ∧ y i ∈ G j) ∧
      (∀ i, Tracks M A B extra (F i) (x i) ∧
        Tracks M B (fun z ↦ ¬ A z) extra (G i) (y i)) ∧
      (∀ i, ExtremeOver M b extra (G i) (y i)) ∧
      (l = b → ∀ i, ExtremeOver M (7 - b) extra (F i) (x i))

theorem OppositeAsymmetry.extreme (h : OppositeAsymmetry M) (nr : ¬ RootInExtension M) :
    ExtremeMixed M := by
  obtain ⟨P,Q,b,k,u,v⟩ := h
  refine ⟨P,Q,b,b,k,k,fun z p q ↦ nr
    (AnchoredHalf.extension (u.fromSupport.sharedRoot v.fromSupport p q)),
    fun extra keep ↦ ?_⟩
  obtain ⟨x,y,a,l,c,d,F,G,o,t,m⟩ := (u.trackExtreme extra).asymmetric (v.trackExtreme extra)
  obtain ⟨⟨i,j⟩,_,s⟩ := m 0 1 (by decide)
  have f := (t 1).1.2 _ (keep _ i)
  have g := (t 1).1.2 _ (keep _ j)
  have r := (t 1).2.2 _ (keep _ s)
  rw [(o.chains 0 1 (by decide)).1] at f
  rw [flip M o.blue (o.late 1 0 (by decide))] at g
  rw [(o.chains 0 1 (by decide)).2] at r
  have := o.first
  have := o.second
  have := o.blue
  unfold Red at f g r
  have e : c = 7 - b := by omega
  have p : d = b := by omega
  have q : l = b := by omega
  exact ⟨x,y,a,F,G,by rwa [e,p,q] at o,m,fun i ↦ ⟨(t i).1.1,(t i).2.1⟩,
    fun i ↦ (t i).2.2,fun _ i ↦ (t i).1.2⟩

theorem PageCover.Vertex.EndReturn.extremeMixed (m : EndReturn A B C b d)
    (nr : ¬ RootInExtension M) (u : EndReturn.LeafSample A B C b)
    (v : EndFrom M B.val (fun z ↦ ¬ C.val z) b) : ExtremeMixed M := by
  have cb : C.Adj B := by
    intro F
    obtain ⟨x,o,h,t,_⟩ := u F
    exact ⟨x,o,h,t⟩
  have k := m.blue
  refine ⟨C.val,B.val,b,7 - b,k,br k,fun z p q ↦ nr
    (AnchoredHalf.extension (From.sharedRoot cb v.fromSupport p q)),
    fun extra keep ↦ ?_⟩
  have l : Samples M C.val B.val (fun F z ↦ Tracks M C.val B.val extra F z ∧
      ¬ A.val z ∧ ¬ C.val z ∧ ∀ t ∈ F, ¬ A.val t → Red (M.L t z) ∨ M.L t z = 7 - b) := by
    intro F
    obtain ⟨z,o,h,t,p,q,r⟩ := u (extra F)
    exact ⟨z,fun n ↦ o (keep _ n),h,fun x n ↦ t x (keep _ n),⟨h,o,t⟩,p,q,
      fun x n ↦ r x (keep _ n)⟩
  obtain ⟨E,e⟩ := forcesNotOfNotFrom (noSelf B)
  have h : Samples M B.val (fun z ↦ ¬ C.val z) (fun F z ↦
      Tracks M B.val (fun z ↦ ¬ C.val z) extra F z ∧ ¬ B.val z ∧ ExtremeOver M b extra F z) := by
    classical
    intro F
    obtain ⟨z,o,h,t,r⟩ := v (extra F ∪ E)
    have sub : extra F ⊆ extra F ∪ E := Finset.subset_union_left
    exact ⟨z,fun n ↦ o (sub (keep _ n)),h,fun x n ↦ t x (sub (keep _ n)),
      ⟨h,fun n ↦ o (sub n),fun x n ↦ t x (sub n)⟩,
      e _ (fun n ↦ o (by simp [n])) (fun x n ↦ t x (by simp [n])),fun x n ↦ r x (sub n)⟩
  obtain ⟨x,y,a,w,c,j,F,G,o,t,s⟩ := l.asymmetric h
  have f := (t 1).1.2.2.2 _ (s 0 1 (by decide)).1.1 (t 0).1.2.1
  have g := (t 1).2.2.2 _ (keep _ (s 0 1 (by decide)).2.2)
  have r := m.order (t 0).2.2.1 (t 0).2.1.1 (t 1).1.2.1 (t 1).1.2.2.1
  rw [(o.chains 0 1 (by decide)).1] at f
  rw [(o.chains 0 1 (by decide)).2] at g
  rw [o.late 1 0 (by decide)] at r
  have := o.first
  have := o.second
  have := o.blue
  unfold Red at f g
  have p : c = 7 - b := by omega
  have q : j = b := by omega
  have z : w = 7 - b := by omega
  exact ⟨x,y,a,F,G,by rwa [p,q,z] at o,s,fun i ↦ ⟨(t i).1.1,(t i).2.1⟩,
    fun i ↦ (t i).2.2.2,fun e ↦ by omega⟩

theorem rootOrExtremeMixed [Nonempty X] (M : code.Rep X) :
    RootInExtension M ∨ ExtremeMixed M := by
  refine or_iff_not_imp_left.mpr fun nr ↦ ?_
  rcases (rootOrEndPattern M).resolve_left nr with h|⟨A,B,C,b,d,m,e,x,y⟩
  · exact OppositeAsymmetry.extreme h nr
  have no : ¬ From M C.val (fun z ↦ A.val z ∧ B.val z) := by
    intro v
    exact nr (commonSuccessor v (x.meet e.1).fromSupport B.property)
  rcases m.leafSample no with h|h
  · exact m.extremeMixed nr h y
  exact m.reverse.extremeMixed nr h x

theorem catalogRootOrExtremeMixed {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let M := sound.repOfNetwork sat
    RootInExtension M ∨ ExtremeMixed M := by
  let : Nonempty X := ⟨root⟩
  exact rootOrExtremeMixed _

end RACatalog.S0N2.RA79
