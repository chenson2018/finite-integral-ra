/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathCellOrder
public import Solution.Theory.RA79.ShortCell5
public import Solution.Theory.RA79.ShortCell6

/-!
# A single isolated edge cannot accompany a path on five or six vertices

Normalize the signs by the first internal step. The small exclusions
use generic profiles at the listed probes and at a few joint witnesses.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} [Nonempty X] {M : code.Rep X} {b m n : ℕ} {extra : Bool}
  {c : Part M b} {p : ℕ → Node M b}

theorem PathOrder.allCells (a : PathOrder c m extra p) (k : Blue b) (big : 5 ≤ m)
    (only : ∀ t : Part M b, ¬ Single t → t = c)
    (count : Nat.card {t : Part M b // Single t} = n) :
    ∃ V, PathWithCells m extra n V (side (p 0)) ∧ Function.Surjective V ∧
      ∀ i : Fin (m + extra.toNat + 2 * n), i.val < m + extra.toNat → V i = p i.val := by
  have := node_finite M k
  let f := (Finite.equivFinOfCardEq count).symm
  obtain ⟨V,t,path,all⟩ := a.withCells k big f.toEmbedding
  refine ⟨V,t,fun x ↦ all x ?_,path⟩
  by_cases h : Single ((graph M b).connectedComponentMk x)
  · obtain ⟨i,e⟩ := f.surjective ⟨_,h⟩
    exact .inr ⟨i,(congrArg Subtype.val e).symm⟩
  exact .inl (only _ h)

theorem PathOrder.no_one_cell (a : PathOrder c m false p) (k : Blue b)
    (small : m = 5 ∨ m = 6) (only : ∀ t : Part M b, ¬ Single t → t = c)
    (one : Nat.card {t : Part M b // Single t} = 1) : False := by
  obtain ⟨V,t,all,path⟩ := a.allCells k (by omega) only one
  obtain ⟨d,e,r,_,same,u,v,_,w⟩ := a.signs k (no_six M k) (by omega)
  have eq := same (by omega)
  subst e
  rcases small with rfl|rfl
  · apply ShortCell.fail5 k t all r
    · rw [path 1 (by decide),path 2 (by decide)]; exact u
    rw [path 2 (by decide),path 3 (by decide)]; exact v
  apply ShortCell.fail6 k t all r
  · rw [path 1 (by decide),path 2 (by decide)]; exact u
  · rw [path 2 (by decide),path 3 (by decide)]; exact v
  rw [path 3 (by decide),path 4 (by decide)]; exact w

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
