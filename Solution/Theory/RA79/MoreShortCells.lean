/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ShortCells
public import Solution.Theory.RA79.ShortCell52
public import Solution.Theory.RA79.ShortCell53
public import Solution.Theory.RA79.ShortCell54
public import Solution.Theory.RA79.ShortCell62

/-!
# Short paths with several isolated edges

List all isolated components beside the path, with the first
endpoint of each edge on the starting side of the path.
Normalize the signs along the internal edges of the path.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} [Nonempty X] {M : code.Rep X} {b m n : ℕ}
  {c : Part M b} {p : ℕ → Node M b}

theorem PathOrder.no_short_cells (a : PathOrder c m false p) (k : Blue b)
    (only : ∀ t : Part M b, ¬ Single t → t = c)
    (count : Nat.card {t : Part M b // Single t} = n)
    (range : (m = 5 ∧ 1 ≤ n ∧ n ≤ 4) ∨ (m = 6 ∧ 1 ≤ n ∧ n ≤ 2)) : False := by
  by_cases one : n = 1
  · exact a.no_one_cell k (by omega) only (count.trans one)
  obtain ⟨V,t,all,path⟩ := a.allCells k (by omega) only count
  clear count
  obtain ⟨d,e,r,_,same,u,v,_,w⟩ := a.signs k (no_six M k) (by omega)
  have eq := same (by omega)
  subst e
  have first : Fixed (V ⟨1,by omega⟩) (V ⟨2,by omega⟩) d := by
    rwa [path _ (by simp; omega),path _ (by simp; omega)]
  have second : Fixed (V ⟨2,by omega⟩) (V ⟨3,by omega⟩) d := by
    rwa [path _ (by simp; omega),path _ (by simp; omega)]
  rcases range with ⟨rfl,_,_⟩|⟨rfl,_,_⟩
  · have h : n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases h with rfl|rfl|rfl
    · exact ShortCell.fail52 k t all r first second
    · exact ShortCell.fail53 k t all r first second
    exact ShortCell.fail54 k t all r first second
  have h : n = 2 := by omega
  subst n
  apply ShortCell.fail62 k t all r first second
  rw [path 3 (by decide),path 4 (by decide)]
  exact w

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
