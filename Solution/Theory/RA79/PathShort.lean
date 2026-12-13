/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathProfileTable
public import Solution.Theory.RA79.PathComponent
public import Solution.Theory.RA79.PathSides

/-!
# The ten finite tables for a connected graph with a nontrivial path

These are the instances of `Layout.tree` from `certgen/src/ra79/cells/layout.rs`.
The first internal sign is normalized to label 0. The parameter same
indicates whether the last two internal signs are also label 0.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion Checks
variable {X : Type*} {M : code.Rep X} {b m : ℕ} {c : Part M b}
  {extra : Bool} {p : ℕ → Node M b}

namespace ProfileTable

def pathArm (m i : ℕ) : Label := if i = m ∨ i % 2 = 0 then 2 else 3

def pathSign (m : ℕ) (same : Bool) (i j : ℕ) (z : Label) :=
  ((i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 3) ∧ z = 0) ∨
    ((i = m - 4 ∧ j = m - 3 ∨ i = m - 3 ∧ j = m - 2) ∧ z = if same then 0 else 1)

def short (m : ℕ) (extra same : Bool) : ProfileTable (Fin (m + extra.toNat)) where
  arm i := pathArm m i
  edge i j := pathAdj m i j
  sign i j z := pathSign m same i j z ∨ ∃ w, pathSign m same j i w ∧ z = rev w

def possible (T : ProfileTable (Fin m)) := ∃ live link, Realized T live link

end ProfileTable

open ProfileTable

theorem PathOrder.short (a : PathOrder c m extra p) (k : Blue b) (no : ¬ HasSix M b)
    (big : 5 ≤ m) (all : ∀ x, (graph M b).connectedComponentMk x = c) :
    ∃ same, (m ≤ 6 → same = true) ∧ (ProfileTable.short m extra same).possible := by
  have l := side_blue k (p 0)
  obtain ⟨d,e,r,s,eq,f,g,u,v⟩ := a.signs k no big
  let same := decide (d = e)
  have last : e = label (side (p 0)) d (if same then 0 else 1) := by
    split
    · rename_i h
      exact (of_decide_eq_true h).symm
    rename_i h
    have ne : d ≠ e := of_decide_eq_false (Bool.eq_false_iff.mpr h)
    change e = 3 - d
    unfold Red at r s
    omega
  have known {i j z} (t : pathSign m same i j z) :
      Red (label (side (p 0)) d z) ∧ Fixed (p i) (p j) (label (side (p 0)) d z) := by
    rcases t with ⟨t,rfl⟩|⟨t,rfl⟩
    · rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨r,f⟩
      exact ⟨r,g⟩
    rw [← last]
    rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨s,u⟩
    exact ⟨s,v⟩
  let V (i : Fin (m + extra.toNat)) := p i.val
  refine ⟨same,fun t ↦ decide_eq_true (eq t),Numbering.realize
    (V := V) (c := side (p 0)) (d := d) ⟨k,l,r,?_,?_,?_,?_⟩⟩
  · intro x
    obtain ⟨i,t,h⟩ := a.covers x (all x)
    exact ⟨⟨i,t⟩,h⟩
  · intro i
    change side (p i.val) = label _ _ (pathArm m i.val)
    unfold pathArm
    split
    · exact (a.high k i.isLt).mpr (by assumption)
    rename_i h
    have := a.index i.isLt
    exact (a.low k i.isLt).mpr (by omega)
  · exact fun i j ↦ a.adj k no i.isLt j.isLt
  intro i j z h
  rcases h with t|⟨w,t,rfl⟩
  · exact (known t).2
  obtain ⟨red,fixed⟩ := known t
  have rev_eq : label (side (p 0)) d (rev w) = 3 - label (side (p 0)) d w := by
    have all (c : ℕ) (t : Blue c) (a : Red d) :
        ∀ u, Red (label c d u) → label c d (rev u) = 3 - label c d u := by
      unfold Red
      rcases t with rfl|rfl <;> rcases a with rfl|rfl <;> decide +kernel
    exact all _ l r w red
  rw [rev_eq]
  exact fixed.flip red

theorem connected_short (k : Blue b) (no : ¬ HasSix M b)
    (c : Part M b) (big : ¬ Single c) (all : ∀ t : Part M b, t = c) :
    ∃ m extra same, 5 ≤ m ∧ m ≤ 8 ∧ (extra = true → 7 ≤ m) ∧
      (m ≤ 6 → same = true) ∧ (ProfileTable.short m extra same).possible := by
  obtain ⟨m,extra,p,a⟩ := component_order k no c
  obtain ⟨u,t,v⟩ := a.shapes k no
  have long := u.resolve_left (fun h ↦ big ((a.single k no).mpr h))
  obtain ⟨same,g⟩ := a.short k no long (fun _ ↦ all _)
  exact ⟨m,extra,same,long,t,v,g⟩

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
