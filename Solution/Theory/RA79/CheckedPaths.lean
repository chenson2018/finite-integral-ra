/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CheckedCases
public import Solution.Theory.RA79.PathDisconnected
public import Solution.Theory.RA79.IslandBounds
public import Solution.Theory.RA79.ShortCells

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

private theorem path_sizes (k : Blue b) (t w : ℕ) (width : t ≤ 2 * w)
    (bound : ∀ {c m e p}, PathOrder (M := M) (b := b) c m e p → m ≤ t) :
    Nat.card (Node M b) ≤ Nat.card {c : Part M b // Single c} * 2 +
      Nat.card {c : Part M b // ¬ Single c} * t ∧
    Nat.card (Vertex M b) ≤ Nat.card {c : Part M b // Single c} * 1 +
      Nat.card {c : Part M b // ¬ Single c} * w := by
  have no := no_six M k
  refine ⟨countSlots k no id Function.injective_id (fun _ i ↦ i) 2 t ?_
    (fun _ _ _ _ _ _ _ _ _ h ↦ h),?_⟩
  · intro c m e p A i h
    obtain rfl := A.no_extra k
    change i < m at h
    exact ⟨h.trans_le (bound A),fun s ↦ h.trans_eq ((A.single k no).mp s)⟩
  refine countSlots k no Sum.inl (fun _ _ ↦ Sum.inl.inj) (fun _ i ↦ i / 2) 1 w ?_ ?_
  · intro c m e p A i h
    obtain rfl := A.no_extra k
    change i < m at h
    have := bound A
    exact ⟨by omega,fun s ↦ by have := (A.single k no).mp s; omega⟩
  intro c m e p A i hi j hj x y u v same
  obtain rfl := A.no_extra k
  change i < m at hi
  change j < m at hj
  by_contra ne
  have diff := A.main.parity_ne (i := i) (j := j) k (by omega) (by omega) (by omega)
  rw [u,v] at diff
  exact diff rfl

theorem path_bounds (M : code.Rep X) (k : Blue b) :
    Nat.card (Node M b) ≤ 13 ∧ Nat.card (Vertex M b) ≤ 7 := by
  have no := no_six M k
  have count := component_count k no
  have := node_finite M k
  let S := {c : Part M b // Single c}
  let L := {c : Part M b // ¬ Single c}
  by_cases only : Nat.card L ≤ 1
  · unfold L at only
    by_cases few : Nat.card S ≤ 1
    · unfold S at few
      have estimate := path_sizes (M := M) k 8 4 (by decide) fun a ↦ (a.shapes k no).2.1
      omega
    unfold S at few
    by_cases two : Nat.card {c : Part M b // Single c} ≤ 2
    · have estimate := path_sizes (M := M) k 6 3 (by decide) fun a ↦ by
        by_contra! long
        exact few ((a.islandBounds k).2.1 long)
      omega
    have estimate := path_sizes (M := M) k 5 3 (by decide) fun a ↦ by
      by_contra! long
      exact two (if h : 7 ≤ _ then ((a.islandBounds k).2.1 h).trans (by decide)
        else (a.islandBounds k).1 (by omega))
    omega
  have : Nontrivial L := by
    let := Fintype.ofFinite L
    rw [Nat.card_eq_fintype_card] at only
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have lim := large_bound M k
  obtain ⟨c,d,n⟩ := exists_pair_ne L
  have cd : c.val ≠ d.val := fun e ↦ n (Subtype.ext e)
  have unique : Subsingleton S := by
    constructor
    intro x y
    have apart (x : S) (c : L) : x.val ≠ c.val :=
      fun h ↦ c.property (h ▸ x.property)
    rcases pair_cases k cd c.property d.property with ⟨_,_,_,_,_,t⟩|⟨_,_,_,_,t⟩
    · exact Subtype.ext ((t y.val (apart y c) (apart y d)).2 x.val (apart x c) (apart x d))
    exact ((t x.val).elim (apart x c) (apart x d)).elim
  have s : Nat.card S ≤ 1 := by
    let := Fintype.ofFinite S
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr unique
  have estimate := path_sizes (M := M) k 6 3 (by decide) fun {c m e p} a ↦ by
    by_cases small : Single c
    · have := (a.single k no).mp small
      omega
    obtain ⟨d,diff⟩ := exists_ne (⟨c,small⟩ : L)
    have ne : c ≠ d.val := fun t ↦ diff (Subtype.ext t.symm)
    obtain ⟨_,_,_,B⟩ := component_order k no d.val
    have := (a.two B k no ne small d.property).2.2
    omega
  by_cases none : Nat.card S = 0
  · unfold S at none
    omega
  have : Nonempty S := by
    let := Fintype.ofFinite S
    rw [Nat.card_eq_fintype_card] at none
    exact Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero none)
  obtain ⟨x⟩ := this
  have smallPath := path_sizes (M := M) k 5 3 (by decide) fun {c m e p} A ↦ by
    by_cases small : Single c
    · have := (A.single k no).mp small
      omega
    obtain ⟨d,diff⟩ := exists_ne (⟨c,small⟩ : L)
    have ne : c ≠ d.val := fun t ↦ diff (Subtype.ext t.symm)
    obtain ⟨_,_,_,B⟩ := component_order k no d.val
    rcases (A.two B k no ne small d.property).2.2 with ⟨rfl,_⟩|⟨rfl,rfl⟩
    · exact le_rfl
    rcases A.sixRest B k no ne x.val with eq|eq
    · exact (small (eq ▸ x.property)).elim
    exact (d.property (eq ▸ x.property)).elim
  unfold S at s
  omega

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

/-- Three alternatives for completing the contradiction. -/
theorem remaining (M : code.Rep X) (k : Blue b) :
    ((∀ c : Part M b, Single c) ∧ 4 ≤ Nat.card (Cell M b) ∧ Nat.card (Cell M b) ≤ 6) ∨
    (∃ c : Part M b, ∃ m p, (∀ t : Part M b, ¬ Single t → t = c) ∧
      PathOrder c m false p ∧ OnePath m (Nat.card {t : Part M b // Single t})) ∨
    (∃ c d : Part M b, c ≠ d ∧ ¬ Single c ∧ ¬ Single d) := by
  by_cases all : ∀ c : Part M b, Single c
  · exact .inl ⟨all,isolated_range k all⟩
  push Not at all
  obtain ⟨c,big⟩ := all
  by_cases only : ∀ t : Part M b, ¬ Single t → t = c
  · obtain ⟨m,p,A,r⟩ := one_path k big only
    exact .inr (.inl ⟨c,m,p,only,A,r⟩)
  push Not at only
  obtain ⟨d,u,ne⟩ := only
  exact .inr (.inr ⟨d,c,ne,u,big⟩)

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
