/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathWithCells
public import Solution.Theory.RA79.PathProfileRules
public import Solution.Theory.RA79.TwoTreesRules

/-!
# Sampling a path with selected isolated edges

The selected vertices are closed under adjacency even when there are
other components.  This suffices to classify each conditional companion.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph.Islands
open Deletion
variable {X : Type*} {M : code.Rep X} {b s m n c d : ℕ} {extra : Bool}
    {V : Fin (m + extra.toNat + 2 * n) → Node M b} {x y : Node M b}
    {P H L W : Ultrafilter X}

instance decAdj (m : ℕ) (e : Bool) (i j : ℕ) : Decidable (cellsAdj m e i j) := by
  unfold cellsAdj pathAdj
  dsimp
  infer_instance

theorem sub (a : PathWithCells m extra n V s) (i j)
    (h : ∀ t : Fin (m + extra.toNat + 2 * n), cellsAdj m extra i.val t.val →
      cellsAdj m extra j.val t.val) : Subrow (V i) (V j) := by
  intro x f
  obtain ⟨u,rfl⟩ := a.closed i x f
  exact (a.edges j u).mpr (h u ((a.edges i u).mp f))

theorem leaf (a : PathWithCells m extra n V s) (i j)
    (h : ∀ t : Fin (m + extra.toNat + 2 * n), cellsAdj m extra i.val t.val → t = j) :
    IsLeaf (V i) := by
  intro x y f g
  obtain ⟨u,rfl⟩ := a.closed i x f
  obtain ⟨v,rfl⟩ := a.closed i y g
  exact congrArg V ((h u ((a.edges i u).mp f)).trans (h v ((a.edges i v).mp g)).symm)

theorem companion (a : PathWithCells m extra n V s) (k : Blue b) (l : Blue c)
    (i) (h : represents (V i) H) (t : side (V i) = c) (r : Red d)
    (f : Mixed M H L W c d) :
    ∃ j : Fin (m + extra.toNat + 2 * n), cellsAdj m extra i.val j.val ∧ represents (V j) L := by
  obtain ⟨y,eq,g⟩ := represents.of_end k (br l) f.lo
  have ne : side (V i) ≠ side y := by unfold Blue at l; omega
  have e := (h.adjacency g k ne).mpr ⟨_,r,f.hl⟩
  obtain ⟨j,rfl⟩ := a.closed i y e
  exact ⟨j,(a.edges i j).mp e,g⟩

theorem assigned (_a : PathWithCells m extra n V s) (k : Blue b) (l : Blue c)
    (all : Function.Surjective V) (h : AtEnd M c H) :
    ∃ j, side (V j) = c ∧ represents (V j) H := by
  obtain ⟨y,e,g⟩ := represents.of_end k l h
  obtain ⟨j,rfl⟩ := all y
  exact ⟨j,e,g⟩

structure Apart (x y : Node M b) : Prop where
  miss : ∀ {A B}, represents x A → represents y B → ¬ JointRed M A B

theorem apartComp (t : Blue b) (h : Subrow x y) : Apart x y :=
  ⟨fun p q ↦ h.miss t p q⟩

theorem apartNe (t : Blue b) (ne : side x ≠ side y) (h : ¬ (graph M b).Adj x y) : Apart x y :=
  ⟨fun p q e ↦ h ((p.adjacency q t ne).mpr e)⟩

theorem Apart.flip (g : Apart x y) : Apart y x :=
  ⟨fun p q e ↦ g.miss q p e.symm⟩

theorem Apart.left (g : Apart x y) (H : Ultrafilter X) (h : AtEnd M c L)
    (u : represents x H) (v : represents y L) (n : first M H L ≠ c) : False :=
  n (PathTests.missing h (g.miss u v))

theorem Apart.right (g : Apart x y) (L : Ultrafilter X) (h : AtEnd M c H)
    (u : represents x H) (v : represents y L) (n : first M L H ≠ c) : False :=
  n (PathTests.missing h (g.flip.miss v u))

theorem red (k : Blue b) (e : (graph M b).Adj x y) (H L : Ultrafilter X)
    (p : represents x H) (q : represents y L) : Red (first M H L) := by
  have h := p.neighbour q k e
  exact h.2.redFirst (side_blue k x) p.atEnd h.1

theorem hit (k : Blue b) (e : (graph M b).Adj x y) (l : Blue c) (H L : Ultrafilter X)
    (p : represents x H) (q : represents y L) : first M H L ≠ c :=
  rb (red k e H L p q) l

theorem common [Nonempty X] (k : Blue b) (f : IsLeaf x) (g : IsLeaf y) (e : (graph M b).Adj x y)
    (P : Ultrafilter X) (h : AtEnd M c H) (l : AtEnd M d L)
    (p : represents x H) (q : represents y L) (u : first M P H ≠ c)
    (v : first M P L ≠ d) : False := by
  have r := (h.colour P).resolve_right u
  have z := (l.colour P).resolve_right v
  cases x with
  | inl i =>
    cases y with
    | inl j => exact e.elim
    | inr j =>
      have a : Isolated i j := ⟨e,fun _ t ↦ leafLeft.mp f _ _ t e,
        fun _ t ↦ leafRight.mp g _ _ t e⟩
      exact a.no_hits k p q r z
  | inr i =>
    cases y with
    | inr j => exact e.elim
    | inl j =>
      have a : Isolated j i := ⟨e,fun _ t ↦ leafLeft.mp g _ _ t e,
        fun _ t ↦ leafRight.mp f _ _ t e⟩
      exact a.no_hits k q p z r

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph.Islands
