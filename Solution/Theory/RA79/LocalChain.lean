/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LocalBefore
public import Solution.Theory.RA79.ExtremeCases

/-! # Successive centred returns in the absence of roots and mixed chains -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Deletion PageCover PageCover.Vertex
variable {X : Type*} {M : code.Rep X}

theorem forcedAcross [Nonempty X] (M : code.Rep X) (nr : ¬ ManyRootExtension M)
    (nm : ¬ EndPattern M) :
    ∃ (I J : Vertex M) (b : ℕ), Blue b ∧ I.EndAt (7 - b) ∧ J.EndAt b ∧ AcrossEnds I J b := by
  by_cases h : ∃ A b, Blue b ∧ EarlierExtreme M A b
  · obtain ⟨A,b,k,Q,x,y⟩ := h
    let I : Vertex M := ⟨A,x.fromSupport.limit⟩
    have f : EndFrom M I.val Q (7 - (7 - b)) := by rwa [bd k]
    obtain ⟨J,_,_,m,v⟩ := acrossOfAsymmetry (fun h ↦ nm (.inl h)) nr (br k) f y
    exact ⟨I,J,_,br k,m.leftEnd,m.rightEnd,v⟩
  have back (A b) (k : Blue b) : ReflectsAt M A b :=
    fun {_} a ↦ forcesOfNoMiss fun u ↦ h ⟨A,b,k,_,a,u⟩
  by_contra! miss
  apply not_separatedEnds (M := M)
  refine ⟨fun {_ P} k ↦ back P _ k,fun {_ _ _} _ _ t h ↦ (t.forcesOfOften nr h).atEnd _,?_⟩
  intro b A B k a e u
  have f : EndFrom M B.val A.val (7 - (7 - b)) := by rwa [bd k]
  exact miss B A (7 - b) (br k) (by rwa [bd k]) a (acrossOfHit (br k) (fun h ↦ nm (.inl h)) a f)

theorem forcedLocalCentre [Nonempty X] (M : code.Rep X) (nr : ¬ ManyRootExtension M)
    (nm : ¬ EndPattern M) : ∃ I J A b, LocalCentre (M := M) I J A b := by
  obtain ⟨I,J,b,k,i,j,e⟩ := forcedAcross M nr nm
  obtain ⟨A,p|p⟩ := e.choose nr nm k i j
  · exact ⟨I,J,A,b,p⟩
  exact ⟨J,I,A,7 - b,p⟩

/-- The direction of the blue ends alternates. The arrow of each
centred return runs from the new vertex to the preceding one.
The two outer vertices at each turn see one another in red. -/
structure ReturnChain (M : code.Rep X) (I A : ℕ → Vertex M) (b : ℕ → ℕ) : Prop where
  edge : ∀ n, LocalCentre (I (n+1)) (I n) (A n) (b n)
  alternate : ∀ n, b (n+1) = 7 - b n
  chord : ∀ n, Forces M (I n).val (I (n+2)).val ∧ Forces M (I (n+2)).val (I n).val

theorem forcedReturnChain [Nonempty X] (M : code.Rep X) (nr : ¬ ManyRootExtension M)
    (nm : ¬ EndPattern M) : ∃ I A b, ReturnChain M I A b := by
  classical
  let T := {s : Vertex M × Vertex M × Vertex M × ℕ // LocalCentre s.1 s.2.1 s.2.2.1 s.2.2.2}
  let step (s t : T) := t.val.2.1 = s.val.1 ∧ t.val.2.2.2 = 7 - s.val.2.2.2 ∧
    Forces M s.val.2.1.val t.val.1.val ∧ Forces M t.val.1.val s.val.2.1.val
  have next (s : T) : ∃ t, step s t := by
    obtain ⟨H,B,p,u⟩ := s.property.before nr nm
    exact ⟨⟨(H,s.val.1,B,_),p⟩,rfl,rfl,u⟩
  choose f h using next
  obtain ⟨I,J,A,b,p⟩ := forcedLocalCentre M nr nm
  let g : ℕ → T := Nat.rec ⟨(I,J,A,b),p⟩ (fun _ t ↦ f t)
  have v (n : ℕ) : step (g n) (g (n+1)) := h (g n)
  refine ⟨fun n ↦ (g n).val.2.1,fun n ↦ (g n).val.2.2.1,fun n ↦ (g n).val.2.2.2,
    fun n ↦ ?_,fun n ↦ (v n).2.1,fun n ↦ ?_⟩
  · rw [(v n).1]
    exact (g n).property
  rw [(v (n+1)).1]
  exact (v n).2.2

theorem catalogReturnChain {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    ManyRootExtension R ∨ MixedHalf R ∨ ∃ I A b, ReturnChain R I A b := by
  let : Nonempty X := ⟨root⟩
  exact or_iff_not_imp_left.mpr fun nr ↦ or_iff_not_imp_left.mpr
    (fun nm ↦ forcedReturnChain _ nr (fun h ↦ nm h.mixed.mixed))

end RACatalog.S0N2.RA79
