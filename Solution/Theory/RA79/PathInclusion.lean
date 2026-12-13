/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathHeight

/-!
# Intersections and height of the inclusion order

If two distinct neighbourhoods contain a third, their intersection
is exactly the third neighbourhood. This also holds for the vertices
of the reduced graph, which are defined by these sets.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {A B C : Ultrafilter X}

private theorem oneDifference (k : Blue b)
    (a : AtEnd M b A) (g : AtEnd M b B) (c : AtEnd M b C)
    (ag : neighbours M b A ⊆ neighbours M b B)
    (ac : neighbours M b A ⊆ neighbours M b C)
    (cg : ¬ neighbours M b C ⊆ neighbours M b B) :
    neighbours M b B ∩ neighbours M b C ⊆ neighbours M b A := by
  obtain ⟨P,p⟩ := neighbours_nonempty M k A
  obtain ⟨R,r,n⟩ := Set.not_subset.mp cg
  rintro Q ⟨q,t⟩
  by_contra m
  exact PathTests.height k a g c p.1 q.1 r.1 p.2 (fun j ↦ m ⟨q.1,j⟩)
    (fun j ↦ n (ag ⟨r.1,j⟩)) (ag p).2 q.2 (fun j ↦ n ⟨r.1,j⟩) (ac p).2 t.2 r.2 ag ac

theorem neighbours_inter (k : Blue b)
    (a : AtEnd M b A) (g : AtEnd M b B) (c : AtEnd M b C)
    (ag : neighbours M b A ⊆ neighbours M b B)
    (ac : neighbours M b A ⊆ neighbours M b C)
    (ne : neighbours M b B ≠ neighbours M b C) :
    neighbours M b B ∩ neighbours M b C = neighbours M b A := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter ag ac)
  by_cases cg : neighbours M b C ⊆ neighbours M b B
  · rw [Set.inter_comm]
    exact oneDifference k a c g ac ag fun gc ↦ ne (Set.Subset.antisymm gc cg)
  exact oneDifference k a g c ag ac cg

theorem neighbours_height (k : Blue b)
    (a : AtEnd M b A) (g : AtEnd M b B) (c : AtEnd M b C)
    (ag : neighbours M b A ⊂ neighbours M b B)
    (gc : neighbours M b B ⊂ neighbours M b C) : False := by
  have e := neighbours_inter k a g c ag.1 (ag.1.trans gc.1) gc.ne
  exact ag.2 fun _ p ↦ e ▸ (show _ ∈ neighbours M b B ∩ neighbours M b C from ⟨p,gc.1 p⟩)

namespace CrossingGraph
variable {i j l : Vertex M b}

theorem vertex_inter (k : Blue b) (ij : i.val ⊆ j.val)
    (il : i.val ⊆ l.val) (ne : j ≠ l) : j.val ∩ l.val = i.val := by
  obtain ⟨A,a,ea⟩ := inhabited i
  obtain ⟨B,g,eg⟩ := inhabited j
  obtain ⟨C,c,ec⟩ := inhabited l
  rw [← ea,← eg] at ij
  rw [← ea,← ec] at il
  rw [← ea,← eg,← ec]
  exact neighbours_inter k a g c ij il
    (fun e ↦ ne (Subtype.ext (eg.symm.trans (e.trans ec))))

theorem vertex_height (k : Blue b) (ij : i.val ⊂ j.val) (jl : j.val ⊂ l.val) : False := by
  have e := vertex_inter k ij.1 (ij.1.trans jl.1) (fun eq ↦ jl.ne (congrArg Subtype.val eq))
  exact ij.2 fun _ p ↦ e ▸ (show _ ∈ j.val ∩ l.val from ⟨p,jl.1 p⟩)

end CrossingGraph
end RACatalog.S0N2.RA79.PairSamples
