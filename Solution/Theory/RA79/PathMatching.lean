/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathInclusion
public import Solution.Theory.RA79.PathPair
public import Solution.Theory.RA79.PathFork

/-!
# Two disjoint strict inclusions cannot share a neighbour

In a family of neighbourhoods sharing a probe, any two strict
inclusions have at least one of their endpoints in common.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ}
  {P Q A B L T : Ultrafilter X}

private theorem absent (l : AtEnd M (7 - b) L) (e : L ∉ neighbours M b P) : ¬ JointRed M P L :=
  fun j ↦ e ⟨l,j⟩

private theorem forkInclusion (k : Blue b)
    (p : AtEnd M b P) (q : AtEnd M b Q) (a : AtEnd M b A) (g : AtEnd M b B)
    (lp : L ∈ neighbours M b P) (lq : L ∈ neighbours M b Q)
    (pa : neighbours M b P ⊂ neighbours M b A) (qb : neighbours M b Q ⊂ neighbours M b B)
    (ab : neighbours M b A ≠ neighbours M b B)
    (pb : neighbours M b P ⊆ neighbours M b B) : neighbours M b P = neighbours M b Q := by
  have i := neighbours_inter k p a g pa.1 pb ab
  by_cases qa : neighbours M b Q ⊆ neighbours M b A
  · exact i.symm.trans (neighbours_inter k q a g qa qb.1 ab)
  have pq : ¬ neighbours M b P ⊆ neighbours M b Q := by
    intro e
    have ne : neighbours M b P ≠ neighbours M b Q := fun f ↦ qa (f ▸ pa.1)
    exact neighbours_height k p q g ⟨e,fun t ↦ ne (Set.Subset.antisymm e t)⟩ qb
  obtain ⟨U,u,uq⟩ := Set.not_subset.mp pq
  obtain ⟨V,v,va⟩ := Set.not_subset.mp qa
  obtain ⟨W,w,wp⟩ := Set.not_subset.mp pa.2
  have wb : W ∉ neighbours M b B := fun z ↦ wp (i ▸ (show W ∈ _ from ⟨w,z⟩))
  exact (PathTests.fork k p q a g lp.1 u.1 v.1 w.1
    lp.2 u.2 (absent v.1 fun z ↦ va (pa.1 z)) (absent w.1 wp)
    lq.2 (absent u.1 uq) v.2 (absent w.1 fun z ↦ wb (qb.1 z))
    (pa.1 lp).2 (pa.1 u).2 (absent v.1 va) w.2
    (pb lp).2 (pb u).2 (qb.1 v).2 (absent w.1 wb) pa.1 pb qb.1).elim

theorem shared_inclusions (k : Blue b)
    (p : AtEnd M b P) (q : AtEnd M b Q) (a : AtEnd M b A) (g : AtEnd M b B)
    (lp : L ∈ neighbours M b P) (lq : L ∈ neighbours M b Q)
    (pa : neighbours M b P ⊂ neighbours M b A) (qb : neighbours M b Q ⊂ neighbours M b B) :
    neighbours M b P = neighbours M b Q ∨ neighbours M b A = neighbours M b B := by
  by_cases ab : neighbours M b A = neighbours M b B
  · exact Or.inr ab
  left
  by_cases pb : neighbours M b P ⊆ neighbours M b B
  · exact forkInclusion k p q a g lp lq pa qb ab pb
  by_cases qa : neighbours M b Q ⊆ neighbours M b A
  · exact (forkInclusion k q p g a lq lp qb pa (Ne.symm ab) qa).symm
  obtain ⟨U,u,ub⟩ := Set.not_subset.mp pb
  obtain ⟨V,v,va⟩ := Set.not_subset.mp qa
  obtain ⟨W,w,wp⟩ := Set.not_subset.mp pa.2
  obtain ⟨Y,y,yq⟩ := Set.not_subset.mp qb.2
  exact (PathTests.pair k p q a g lp.1 u.1 v.1 w.1 y.1
    lp.2 u.2 (absent v.1 fun z ↦ va (pa.1 z)) (absent w.1 wp)
    lq.2 (absent u.1 fun z ↦ ub (qb.1 z)) v.2 (absent y.1 yq)
    (pa.1 lp).2 (pa.1 u).2 (absent v.1 va) w.2
    (qb.1 lq).2 (absent u.1 ub) (qb.1 v).2 y.2 pa.1 qb.1).elim

namespace CrossingGraph
variable {i j p q : Vertex M b} {l : Vertex M (7 - b)}

theorem vertex_inclusions (k : Blue b) (il : adj i l) (jl : adj j l)
    (ip : i.val ⊂ p.val) (jq : j.val ⊂ q.val) : i = j ∨ p = q := by
  obtain ⟨L,z⟩ := inhabited l
  obtain ⟨P,x⟩ := inhabited i
  obtain ⟨Q,y⟩ := inhabited j
  obtain ⟨A,u⟩ := inhabited p
  obtain ⟨B,v⟩ := inhabited q
  rw [← x.2,← u.2] at ip
  rw [← y.2,← v.2] at jq
  have t := shared_inclusions k x.1 y.1 u.1 v.1
    (L := L) ⟨z.1,(adj_iff k x z).mp il⟩ ⟨z.1,(adj_iff k y z).mp jl⟩ ip jq
  rw [x.2,y.2,u.2,v.2] at t
  exact t.imp Subtype.ext Subtype.ext

end CrossingGraph
end RACatalog.S0N2.RA79.PairSamples
