/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossGraph
public import Solution.Theory.RA79.CheckProfiles

/-!
# Graph constraints on the profiles used in the finite checks

The coordinates may include further probes, such as separators. The
tests below apply to every coordinate that records a full vertex.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.Checks
open Filter PairSamples PairSamples.CrossingGraph Deletion
variable {X I : Type*} {M : code.Rep X} {C : I → Set (Ultrafilter X)}
  {x : X} {i j : I} {d : Label} {b : ℕ} {u : Profile I} {v : Vertex M b}

theorem profile_inhabited (M : code.Rep X) (x : X)
    (free : ∀ P ∈ C i, Escapes P) (h : (C i).Nonempty) :
    (profile M C x i).Nonempty := by
  obtain ⟨P,p⟩ := h
  obtain ⟨a,t⟩ := Ultrafilter.eventually_exists_iff.mp
    ((free P p x).mono fun _ n ↦ label_of_ne M n)
  exact ⟨a,P,p,t⟩

theorem profile_colour (p : C i = probes v) (m : d ∈ profile M C x i) :
    Red (atom d) ∨ atom d = b := by
  obtain ⟨P,g,e⟩ := m
  rw [p] at g
  obtain ⟨y,f,t⟩ := (e.and (g.1 {x})).exists
  rw [← f]
  exact t x (Finset.mem_singleton_self _)

theorem profile_target (M : code.Rep X) (x : X) (k : Blue b) (r : Red (atom d))
    (full : ∀ v : Vertex M b, ∃ i, C i = probes v) :
    ∃ i, (∃ v : Vertex M b, C i = probes v) ∧ d ∈ profile M C x i := by
  obtain ⟨P,f,e⟩ := UnsignedEnd.extremeProbe (M := M) k r x
  have h : AtEnd M b ((PageCover.Probe.U X).map P.val) := fun F ↦ f F
  obtain ⟨i,p⟩ := full (vertex h)
  exact ⟨i,⟨_,p⟩,(PageCover.Probe.U X).map P.val,by rw [p]; exact mem_vertex h,
    (EndColumn.read P x).mono fun _ a ↦ a.trans e⟩

theorem generic_cross_colour [Nonempty X] (k : Blue b) (sep : JointSeparation M b)
    {w : Vertex M (7 - b)} (p : C i = probes v) (q : C j = probes w)
    (g : generic M C i u) (m : d ∈ u j) :
    Red (atom d) ↔ adj v w := by
  obtain ⟨H,h,f⟩ := g
  rw [p] at h
  obtain ⟨x,e,t⟩ := (f.and (generic_cross k sep h)).exists
  rw [← e] at m
  obtain ⟨L,l,a⟩ := m
  rw [q] at l
  rw [← t w L l]
  constructor
  · exact fun r ↦ a.mono fun _ b ↦ b.symm ▸ r
  intro s
  obtain ⟨_,eq,r⟩ := (a.and s).exists
  exact eq ▸ r

theorem generic_same_colour [Nonempty X] (k : Blue b) (sep : JointSeparation M b)
    {w : Vertex M b} (p : C i = probes v) (q : C j = probes w)
    (s : v.val ⊆ w.val ∨ w.val ⊆ v.val) (g : generic M C i u) (m : d ∈ u j) :
    atom d = b := by
  obtain ⟨H,h,f⟩ := g
  rw [p] at h
  obtain ⟨x,e,t⟩ := (f.and (generic_same k sep h)).exists
  rw [← e] at m
  refine (profile_colour q m).resolve_left ?_
  obtain ⟨K,l,a⟩ := m
  rw [q] at l
  obtain ⟨_,eq,n⟩ := (a.and (t w s K l)).exists
  rwa [← eq]

end RACatalog.S0N2.RA79.Checks
