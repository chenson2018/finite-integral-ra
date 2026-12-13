/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathDisconnected
public import Solution.Theory.RA79.IslandBounds
public import Solution.Theory.RA79.ShortCells
public import Solution.Theory.RA79.TwoTrees

/-!
# The crossing graph is a disjoint union of paths

In a disconnected graph any path with an extra leaf would have to
coexist with a second component. Comparison with either a second
long path or an isolated edge rules out that extra leaf.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} [Nonempty X] {M : code.Rep X} {b : ℕ}

theorem PathOrder.no_extra {c : Part M b} {m e p} (A : PathOrder c m e p)
    (k : Blue b) : e = false := by
  have no := no_six M k
  cases e with
  | false => rfl
  | true =>
    have long := (A.shapes k no).2.2 rfl
    obtain ⟨d,n⟩ := other_component k c
    by_cases single : Single d
    · exact False.elim <| (by decide : true ≠ false) ((A.islandBounds k).2.2 long ⟨d,single⟩)
    obtain ⟨_,_,_,B⟩ := component_order k no d
    have big : ¬ Single c := by rw [A.single k no]; omega
    exact False.elim <| (by decide : true ≠ false) (A.two B k no n.symm big single).1

theorem paths (M : code.Rep X) (k : Blue b) (c : Part M b) :
    ∃ m p, PathOrder c m false p ∧ (m = 2 ∨ 5 ≤ m) ∧ m ≤ 8 := by
  obtain ⟨m,e,p,A,_,lo,hi,_⟩ := forest_shapes M k c
  obtain rfl := A.no_extra k
  exact ⟨m,p,A,lo,hi⟩

/-- The remaining possibilities for the sole nontrivial path and the
number of isolated edges. Here the path length is counted in vertices. -/
def OnePath (m n : ℕ) :=
  (m = 5 ∧ 2 ≤ n ∧ n ≤ 4) ∨ (m = 6 ∧ n = 2) ∨ ((m = 7 ∨ m = 8) ∧ n = 1)

theorem one_path (k : Blue b) {c : Part M b} (big : ¬ Single c)
    (only : ∀ t : Part M b, ¬ Single t → t = c) :
    ∃ m p, PathOrder c m false p ∧ OnePath m (Nat.card {t : Part M b // Single t}) := by
  have := node_finite M k
  obtain ⟨m,p,A,u,hi⟩ := paths M k c
  have no := no_six M k
  have lo := u.resolve_left (mt (A.single k no).mpr big)
  obtain ⟨d,n⟩ := other_component k c
  have ds : Single d := by_contra fun h ↦ n (only d h)
  have pos {f : Part M b → Prop} (x : {z : Part M b // f z}) :
      0 < Nat.card {z : Part M b // f z} := by
    let := Fintype.ofFinite {z : Part M b // f z}
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨x⟩
  have s := pos (⟨d,ds⟩ : {t : Part M b // Single t})
  have l := pos (⟨c,big⟩ : {t : Part M b // ¬ Single t})
  have cap := component_count k no
  have bounds := A.islandBounds k
  have small : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  refine ⟨m,p,A,?_⟩
  unfold OnePath
  rcases small with t|t|t|t
  · have one : Nat.card {t : Part M b // Single t} ≠ 1 := A.no_one_cell k (.inl t) only
    omega
  · have one : Nat.card {t : Part M b // Single t} ≠ 1 := A.no_one_cell k (.inr t) only
    have := bounds.1 t
    omega
  · have := bounds.2.1 (by omega)
    omega
  have := bounds.2.1 (by omega)
  omega

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
