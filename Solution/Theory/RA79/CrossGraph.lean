/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossClasses

/-!
# The reduced bipartite graph and its ordinary points

The two parts are `Vertex M 3` and `Vertex M 4`. Each vertex is the
neighbourhood common to its probes. Adjacency can be tested on any
representatives. No vertex is isolated and distinct vertices on a
side have different sets of adjacent vertices.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b c : ℕ} {H K L : Ultrafilter X}

theorem JointRed.symm (e : JointRed M H L) : JointRed M L H := by
  obtain ⟨d,r,j⟩ := e
  refine ⟨_,?_,j.reverse⟩
  rcases r with rfl|rfl <;> unfold Red <;> decide

theorem JointSeparation.flip (sep : JointSeparation M b) (k : Blue b) :
    JointSeparation M (7 - b) := by
  intro L H l h j
  rw [bd k] at h ⊢
  obtain ⟨W,w,p,q⟩ := sep H L h l j.symm
  exact ⟨W,w,q,p⟩

namespace CrossingGraph

def Vertex (M : code.Rep X) (b : ℕ) :=
  ↥(neighbours M b '' {H | AtEnd M b H})

def probes (i : Vertex M b) :=
  {H | AtEnd M b H ∧ neighbours M b H = i.val}

theorem inhabited (i : Vertex M b) : (probes i).Nonempty := i.property

def vertex (h : AtEnd M b H) : Vertex M b := ⟨_,H,h,rfl⟩

theorem mem_vertex (h : AtEnd M b H) : H ∈ probes (vertex h) := ⟨h,rfl⟩

theorem finite [Nonempty X] (k : Blue b) (sep : JointSeparation M b) :
    Finite (Vertex M b) := finite_neighbours k sep

theorem nonempty [Nonempty X] (M : code.Rep X) (k : Blue b) :
    Nonempty (Vertex M b) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨P,f,_⟩ := UnsignedEnd.extremeProbe (M := M) k (show Red 1 from Or.inl rfl) x
  have h : AtEnd M b ((PageCover.Probe.U X).map P.val) := fun F ↦ f F
  exact ⟨vertex h⟩

def adj (i : Vertex M b) (j : Vertex M c) :=
  ∃ H ∈ probes i, ∃ L ∈ probes j, JointRed M H L

variable {i i' : Vertex M b} {j : Vertex M (7 - b)}

theorem adj_iff (k : Blue b) (h : H ∈ probes i) (l : L ∈ probes j) :
    adj i j ↔ JointRed M H L := by
  constructor
  · rintro ⟨P,p,Q,q,e⟩
    have a : Q ∈ neighbours M b P := ⟨q.1,e⟩
    rw [p.2,← h.2] at a
    have d : H ∈ neighbours M (7 - b) Q := ⟨by rw [bd k]; exact h.1,a.2.symm⟩
    rw [q.2,← l.2] at d
    exact d.2.symm
  exact fun e ↦ ⟨H,h,L,l,e⟩

theorem has_neighbour (k : Blue b) (i : Vertex M b) :
    ∃ j : Vertex M (7 - b), adj i j := by
  obtain ⟨H,h⟩ := inhabited i
  obtain ⟨L,l,r⟩ := neighbours_nonempty M k H
  exact ⟨vertex l,H,h,L,mem_vertex l,r⟩

theorem subset_of_adj (k : Blue b)
    (s : ∀ j : Vertex M (7 - b), adj i j → adj i' j) : i.val ⊆ i'.val := by
  obtain ⟨H,h⟩ := inhabited i
  obtain ⟨K,g⟩ := inhabited i'
  rw [← h.2,← g.2]
  rintro L ⟨l,r⟩
  exact ⟨l,(adj_iff k g (mem_vertex l)).mp (s (vertex l) ⟨H,h,L,mem_vertex l,r⟩)⟩

theorem reduced (k : Blue b) (e : ∀ j : Vertex M (7 - b), adj i j ↔ adj i' j) : i = i' := by
  apply Subtype.ext
  exact Set.Subset.antisymm (subset_of_adj k fun j ↦ (e j).mp)
    (subset_of_adj k fun j ↦ (e j).mpr)

theorem generic_cross [Nonempty X] (k : Blue b) (sep : JointSeparation M b)
    (h : H ∈ probes i) :
    ∀ᶠ x in H, ∀ j : Vertex M (7 - b), ∀ L ∈ probes j,
      (∀ᶠ y in L, Red (M.L x y)) ↔ adj i j := by
  apply (generic_neighbours k sep h.1).mono
  intro x e j L l
  rw [adj_iff k h l]
  have m : L ∈ hitsAcross M b x ↔ L ∈ neighbours M b H := by rw [e]
  exact ⟨fun r ↦ (m.mp ⟨l.1,r⟩).2,fun r ↦ (m.mpr ⟨l.1,r⟩).2⟩

theorem generic_same [Nonempty X] (k : Blue b) (sep : JointSeparation M b)
    (h : H ∈ probes i) :
    ∀ᶠ x in H, ∀ j : Vertex M b, (i.val ⊆ j.val ∨ j.val ⊆ i.val) →
      ∀ K ∈ probes j, ∀ᶠ y in K, ¬ Red (M.L x y) := by
  apply (generic_neighbours k sep h.1).mono
  intro x e j s K g
  apply (generic_neighbours k sep g.1).mono
  intro y f
  rw [← h.2,← g.2,← e,← f] at s
  exact s.elim (hitsAcross_inclusion k) fun a r ↦ hitsAcross_inclusion k a (reverseRed M r)

end CrossingGraph
end RACatalog.S0N2.RA79.PairSamples
