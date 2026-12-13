/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathForest
public import Solution.Theory.RA79.DirectedCycles

/-!
# The only obstruction to acyclicity is a chordless six-cycle

Every chordless cycle of length at least eight would be directed.
In the absence of a chordless six-cycle the square test also applies.
Consequently the usual undirected graph is a forest.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Deletion
variable {X : Type*} {M : code.Rep X} {b n : ℕ}

theorem ChordlessPattern.noLong (k : Blue b) {p : Fin n → Ultrafilter X}
    (a : ChordlessPattern M b n p) : False := by
  obtain ⟨d,r,h⟩ := a.directed k
  exact h.noLong (jointSeparation M k) k r a.even a.size

namespace CrossingGraph

theorem Chordless.noLong (k : Blue b) {f : Fin n → Vertex M b}
    {g : Fin n → Vertex M (7 - b)} (c : Chordless f g) (size : 4 ≤ n) : False := by
  obtain ⟨p,t⟩ := c.pattern k size
  exact t.noLong k

theorem noRing (k : Blue b) (no : ¬ HasSix M b)
    {p : ℕ → Vertex M b ⊕ Vertex M (7 - b)} (a : Ring (graph M b) p n) : False := by
  obtain ⟨m,q,_,r,h⟩ := a.reduce
  obtain ⟨f,g,u,c⟩ := r.chordless h
  exact c.noLong k (u.notSmall k no c)

theorem noAlternating (k : Blue b) (no : ¬ HasSix M b)
    {f : Fin n → Vertex M b} {g : Fin n → Vertex M (7 - b)} (a : Alternating f g) : False := by
  obtain ⟨p,h⟩ := a.ring
  exact noRing k no h

theorem acyclic (k : Blue b) (no : ¬ HasSix M b) : (graph M b).IsAcyclic :=
  fun _ _ a ↦ noRing k no (ring_of_cycle a)

theorem HasSix.cycle (h : HasSix M b) : ¬ (graph M b).IsAcyclic := by
  obtain ⟨f,g,h⟩ := h
  have hf : Function.Injective f := by
    intro i j e
    by_contra n
    exact (h j j).mp (e ▸ (h i j).mpr n) rfl
  have hg : Function.Injective g := by
    intro i j e
    by_contra n
    exact (h i i).mp (e.symm ▸ (h i j).mpr n) rfl
  have e (i j : Fin 3) (n : i ≠ j) : (graph M b).Adj (.inl (f i)) (.inr (g j)) :=
    (h i j).mpr n
  let w : (graph M b).Walk (.inl (f 0)) (.inl (f 0)) :=
    .cons (e 0 1 (by decide)) (.cons (e 2 1 (by decide)).symm
      (.cons (e 2 0 (by decide)) (.cons (e 1 0 (by decide)).symm
      (.cons (e 1 2 (by decide)) (.cons (e 0 2 (by decide)).symm .nil)))))
  intro a
  apply a w
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  simp [w,SimpleGraph.Walk.cons_isPath_iff,hf.eq_iff,hg.eq_iff]

theorem acyclic_iff (M : code.Rep X) (k : Blue b) : (graph M b).IsAcyclic ↔ ¬ HasSix M b :=
  ⟨fun a h ↦ h.cycle a,acyclic k⟩

end CrossingGraph
end RACatalog.S0N2.RA79.PairSamples
