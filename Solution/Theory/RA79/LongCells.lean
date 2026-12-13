/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathDisconnected
public import Solution.Theory.RA79.ShortCells
public import Solution.Theory.RA79.TwoTrees
public import Solution.Theory.RA79.IslandBounds
public import Solution.Theory.RA79.LongCell7
public import Solution.Theory.RA79.LongCell7R
public import Solution.Theory.RA79.LongCell8
public import Solution.Theory.RA79.LongCell8R

/-!
# A component has at most six vertices on its longest path

For a seven- or eight-vertex path, disconnection and the bounds on
other components leave exactly one isolated edge and no extra leaf.
The fixed signs at the two ends give four possibilities. Each is
excluded by sampling profiles, separators and joint witnesses.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} [Nonempty X] {M : code.Rep X} {b m : ℕ}
  {c : Part M b} {e : Bool} {p : ℕ → Node M b}

theorem PathOrder.no_long_one_cell (A : PathOrder c m false p) (k : Blue b)
    (size : m = 7 ∨ m = 8) (only : ∀ t : Part M b, ¬ Single t → t = c)
    (one : Nat.card {t : Part M b // Single t} = 1) : False := by
  obtain ⟨V,a,all,path⟩ := A.allCells k (by omega) only one
  obtain ⟨d,f,r,s,_,l,h,u,v⟩ := A.signs k (no_six M k) (by omega)
  have t : f = d ∨ f = 3 - d := by unfold Red at r s; omega
  rcases size with rfl|rfl
  · have x := path 1 (by decide)
    have y := path 2 (by decide)
    have z := path 3 (by decide)
    have w := path 4 (by decide)
    have g := path 5 (by decide)
    rcases t with rfl|rfl
    · apply ShortCell.fail7 k a all r <;> simp only [x,y,z,w,g] <;> assumption
    apply ShortCell.fail7R k a all r <;> simp only [x,y,z,w,g] <;> assumption
  have x := path 1 (by decide)
  have y := path 2 (by decide)
  have z := path 3 (by decide)
  have w := path 4 (by decide)
  have g := path 5 (by decide)
  have j := path 6 (by decide)
  rcases t with rfl|rfl
  · apply ShortCell.fail8 k a all r <;> simp only [x,y,z,w,g,j] <;> assumption
  apply ShortCell.fail8R k a all r <;> simp only [x,y,z,w,g,j] <;> assumption

theorem PathOrder.upperSix (A : PathOrder c m e p) (k : Blue b) : m ≤ 6 := by
  by_contra! h
  have no := no_six M k
  have size : m = 7 ∨ m = 8 := by have := A.shapes k no; omega
  have big : ¬ Single c := by rw [A.single k no]; omega
  have only (t : Part M b) (u : ¬ Single t) : t = c := by
    by_contra ne
    obtain ⟨_,_,_,B⟩ := component_order k no t
    have := (A.two B k no (Ne.symm ne) big u).2.2
    omega
  obtain ⟨t,ne⟩ := other_component k c
  have st : Single t := by by_contra u; exact ne (only t u)
  have bnd := A.islandBounds k
  have := node_finite M k
  have : Nonempty {t : Part M b // Single t} := ⟨⟨t,st⟩⟩
  have single : 0 < Nat.card {t : Part M b // Single t} := Nat.card_pos
  have upper := bnd.2.1 h
  obtain rfl := bnd.2.2 h ⟨_,st⟩
  exact A.no_long_one_cell k size only (by omega)

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
