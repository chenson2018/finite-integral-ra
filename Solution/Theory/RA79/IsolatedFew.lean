/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Four
public import Solution.Theory.RA79.HexagonPoint
public import Solution.Theory.RA79.IsolatedMarks
public import Solution.Theory.RA79.PathTreeCount

/-!
# At least three isolated edges in a forest with no larger component

If every point sees both red signs in one high class, choosing one such
class per point properly colours the red graph. With at most three
classes this is impossible. A point lacking a mixed high class needs
two high classes and at least one more cell for its low targets.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Filter Deletion SimpleGraph
variable {X : Type*} {M : code.Rep X} {b : ℕ}

theorem Single.leaf {x : Node M b}
    (s : Single ((graph M b).connectedComponentMk x)) : IsLeaf x := by
  obtain ⟨p,q,e,a,u,v⟩ := s
  obtain ⟨w⟩ := (ConnectedComponent.eq.mp e).symm
  suffices ∀ y z, (graph M b).Walk y z → (z = p ∨ z = q) → y = p ∨ y = q by
    rcases this _ _ w (.inl rfl) with rfl|rfl
    · exact u
    exact v
  intro y z w
  induction w with
  | nil => exact id
  | cons edge _ ih =>
    intro f
    rcases ih f with rfl|rfl
    · exact .inr (u _ _ edge.symm a)
    exact .inl (v _ _ edge.symm a.symm)

theorem isolated_of_single (s : ∀ c : Part M b, Single c)
    {i : Vertex M b} {j : Vertex M (7 - b)} (e : adj i j) : Isolated i j :=
  ⟨e,fun q f ↦ leafLeft.mp (s _).leaf q j f e,
    fun p f ↦ leafRight.mp (s _).leaf p i f e⟩

namespace Cell

def Supplied (M : code.Rep X) (b : ℕ) :=
  ∀ (x : X) d, Red d →
    (∃ c : Cell M b, ∃ U ∈ probes c.high, first M (pure x) U = d) ∧
    (∃ c : Cell M b, ∃ U ∈ probes c.low, first M (pure x) U = d)

theorem supplied (k : Blue b) (s : ∀ c : Part M b, Single c) : Supplied M b := by
  intro x d r
  constructor
  · obtain ⟨U,_,_,_,h⟩ := Hexagon.target M x (br k) r
    obtain ⟨j,e⟩ := has_neighbour k (vertex (h.backTarget k))
    exact ⟨⟨_,j,isolated_of_single s e⟩,U,mem_vertex (h.backTarget k),h.sign⟩
  obtain ⟨U,_,_,_,h⟩ := Hexagon.target M x k r
  have e : ∃ i : Vertex M b, adj i (vertex h.target) := by
    obtain ⟨i,e⟩ := has_neighbour (br k) (vertex h.target)
    rcases k with rfl|rfl <;> exact ⟨i,e.flip⟩
  obtain ⟨i,e⟩ := e
  exact ⟨⟨i,_,isolated_of_single s e⟩,U,mem_vertex h.target,h.sign⟩

variable [Nonempty X] [Fintype (Cell M b)]

theorem notAllBoth (k : Blue b) (few : Fintype.card (Cell M b) ≤ 3) :
    ∃ x : X, ∀ c : Cell M b, ¬ Both (pure x) c.high := by
  by_contra! h
  choose c u using h
  let f := (Fintype.equivFin (Cell M b)).toEmbedding.trans (Fin.castLEEmb few)
  apply noProperThree M (fun x ↦ f (c x))
  intro x y r eq
  have v : Both (pure y) (c x).high := (f.injective eq).symm ▸ u y
  let p := (c x).pick k
  have m {P : Ultrafilter X} (a : Both P (c x).high) :=
    (c x).isolated.both_high k p.high p.low p.sep a
  exact (c x).isolated.miss_high k p.high p.low p.sep (u x) ((m v).trans (m (u x)).symm)
    ⟨_,r,orderedJoint (firstPurePure M x y)⟩

theorem three_le (k : Blue b) (s : Supplied M b) : 3 ≤ Fintype.card (Cell M b) := by
  by_cases few : Fintype.card (Cell M b) ≤ 3
  case neg => omega
  obtain ⟨x,h⟩ := notAllBoth k few
  obtain ⟨⟨i,H,u,p⟩,⟨l,L,w,t⟩⟩ := s x 1 (.inl rfl)
  obtain ⟨⟨j,J,v,q⟩,_⟩ := s x 2 (.inr rfl)
  have ij : i ≠ j := by
    rintro rfl
    apply h i
    rintro d (rfl|rfl)
    · exact ⟨H,u,p⟩
    exact ⟨J,v,q⟩
  have il : i ≠ l := by
    rintro rfl
    exact i.isolated.no_hits k u w (.inl p) (.inl t)
  have jl : j ≠ l := by
    rintro rfl
    exact j.isolated.no_hits k v w (.inr q) (.inl t)
  exact
    Finset.two_lt_card.mpr ⟨i,Finset.mem_univ _,j,Finset.mem_univ _,l,Finset.mem_univ _,
      ij,il,jl⟩

end Cell
end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
