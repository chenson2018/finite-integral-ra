/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossChoice
public import Solution.Theory.RA79.CheckedReciprocity
public import Solution.Theory.RA79.ParallelSix

/-!
# Induced matchings of terminal edges have at most six members

The leaf may lie on either side, independently for each edge. The
opposite endpoint must have degree at most two. The bound uses only
the absence of cross edges among the selected pairs.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Filter Deletion
variable {X : Type*} [Nonempty X] {M : code.Rep X} {b : ℕ}

theorem terminal_choice (k : Blue b) {i : Vertex M b} {j : Vertex M (7 - b)}
    (a : Terminal i j ∨ Terminal j i) : Choice M b (probes i) (probes j) := by
  rcases a with u|u
  · exact u.choice k (jointSeparation M k)
  apply Choice.flip k
  rcases k with rfl|rfl
  · exact u.choice (b := 4) (.inr rfl) (jointSeparation M (.inr rfl))
  exact u.choice (b := 3) (.inl rfl) (jointSeparation M (.inl rfl))

theorem terminal_matching {I : Type*} [Fintype I] (k : Blue b)
    (A : I → Vertex M b) (B : I → Vertex M (7 - b))
    (edges : ∀ i, Terminal (A i) (B i) ∨ Terminal (B i) (A i))
    (apart : ∀ i j, i ≠ j → ¬ adj (A i) (B j)) : Fintype.card I ≤ 6 := by
  have pick := fun i ↦ terminal_choice k (edges i)
  unfold Choice at pick
  choose H h L l S sep avoid using pick
  apply parallelSixCard k H L S sep
  · rintro i j ne ⟨r,_⟩
    exact apart i j ne ⟨_,h i,_,l j,_,r,separate M _ _⟩
  intro i j ne
  apply avoid i (S j)
  refine ⟨(sep j).free,?_,?_⟩
  · intro P p w
    have r := (betweenHits k p.1 (sep j).lo w (sep j).right).1
    exact apart i j ne ⟨P,p,_,l j,_,r,separate M _ _⟩
  intro Q q w
  have r := (betweenHits k (sep j).hi q.1 (sep j).left w).1
  exact apart j i ne.symm ⟨_,h j,Q,q,_,r,separate M _ _⟩

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
