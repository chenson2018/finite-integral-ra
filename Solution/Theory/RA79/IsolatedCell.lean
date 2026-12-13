/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossMatching
public import Solution.Theory.RA79.HiddenPartnerRules
public import Solution.Theory.RA79.LateWindow

/-!
# Complete components of the crossing graph

After identifying probes with equal neighbourhoods, a complete component
is a single isolated edge. A separator at any pair of representatives
detects the two classes. A generic point of each side has exactly the
opposite class for its targets at the other end, with both signs available.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b c d : ℕ} {H L P Q S : Ultrafilter X}

def Isolated (i : Vertex M b) (j : Vertex M c) :=
  adj i j ∧ (∀ q : Vertex M c, adj i q → q = j) ∧
    ∀ p : Vertex M b, adj p j → p = i

def Both (P : Ultrafilter X) (i : Vertex M b) :=
  ∀ d, Red d → ∃ H ∈ probes i, first M P H = d

theorem Isolated.terminal {i : Vertex M b} {j : Vertex M c} (a : Isolated i j) :
    Terminal i j :=
  ⟨a.1,a.2.1,fun p q u v _ _ ↦ (a.2.2 p u).trans (a.2.2 q v).symm⟩

theorem Isolated.symm {i : Vertex M b} {j : Vertex M c} (a : Isolated i j) :
    Isolated j i := by
  have rev {b c} {p : Vertex M b} {q : Vertex M c} (e : adj p q) : adj q p := by
    obtain ⟨A,u,B,v,w⟩ := e
    exact ⟨B,v,A,u,w.symm⟩
  exact ⟨rev a.1,fun _ e ↦ a.2.2 _ (rev e),fun _ e ↦ a.2.1 _ (rev e)⟩

structure Cell {X : Type*} (M : code.Rep X) (b : ℕ) where
  high : Vertex M b
  low : Vertex M (7 - b)
  isolated : Isolated high low

namespace Cell

variable {u v : Cell M b}

theorem high_injective : Function.Injective (high (M := M) (b := b)) := by
  rintro ⟨i,j,a⟩ ⟨p,q,g⟩ (e : i = p)
  subst p
  have e := a.2.1 q g.1
  subst q
  rfl

theorem low_injective : Function.Injective (low (M := M) (b := b)) := by
  intro u v h
  apply high_injective
  exact v.isolated.2.2 _ (by rw [← h]; exact u.isolated.1)

theorem apart (n : u ≠ v) : ¬ adj u.high v.low :=
  fun e ↦ n (high_injective (v.isolated.2.2 _ e))

variable [Nonempty X]

theorem finite (M : code.Rep X) (k : Blue b) : Finite (Cell M b) := by
  let := CrossingGraph.finite k (jointSeparation M k)
  exact Finite.of_injective _ high_injective

theorem card (M : code.Rep X) (k : Blue b) [Fintype (Cell M b)] :
    Fintype.card (Cell M b) ≤ 6 :=
  terminal_matching k high low (fun u ↦ .inl u.isolated.terminal)
    (fun _ _ n ↦ apart n)

structure Rep (u : Cell M b) where
  H : Ultrafilter X
  L : Ultrafilter X
  W : Ultrafilter X
  high : H ∈ probes u.high
  low : L ∈ probes u.low
  sep : Separates M H L W b
  avoid : ∀ T, Foreign M b (probes u.high) (probes u.low) T →
    ¬ (Red (first M H T) ∧ Red (first M L T))

noncomputable def pick (u : Cell M b) (k : Blue b) : u.Rep :=
  Classical.choice (by
    obtain ⟨H,h,L,l,W,s,g⟩ := terminal_choice k (.inl u.isolated.terminal)
    exact ⟨⟨H,L,W,h,l,s,g⟩⟩)

end Cell

variable {i : Vertex M b} {j : Vertex M (7 - b)}

theorem Isolated.low_of_joint (a : Isolated i j) (h : H ∈ probes i)
    (l : AtEnd M (7 - b) L) (e : JointRed M H L) : L ∈ probes j :=
  a.2.1 _ ⟨H,h,L,mem_vertex l,e⟩ ▸ mem_vertex l

theorem Isolated.high_of_joint (a : Isolated i j) (l : L ∈ probes j)
    (h : AtEnd M b H) (e : JointRed M L H) : H ∈ probes i :=
  a.2.2 _ ⟨H,mem_vertex h,L,l,e.symm⟩ ▸ mem_vertex h

theorem Isolated.left (a : Isolated i j) (k : Blue b) (h : H ∈ probes i) (r : Red d) :
    ∃ L ∈ probes j, Joint M H L d := a.terminal.left k H h d r

theorem Isolated.right (a : Isolated i j) (k : Blue b) (l : L ∈ probes j) (r : Red d) :
    ∃ H ∈ probes i, Joint M L H d := by
  rcases k with rfl|rfl
  · exact a.symm.left (b := 4) (.inr rfl) l r
  exact a.symm.left (b := 3) (.inl rfl) l r

variable [Nonempty X]

theorem independent (k : Blue b) (h : H ∈ probes i) (p : P ∈ probes i) :
    ¬ JointRed M H P :=
  fun e ↦ jointRed_iff.mp e (comparable_neighbours k (jointSeparation M k)
    h.1 p.1 (h.2.trans p.2.symm).subset)

theorem Isolated.low_iff (a : Isolated i j) (k : Blue b)
    (h : H ∈ probes i) (l : L ∈ probes j) (s : Separates M H L S b)
    (p : AtEnd M (7 - b) P) : P ∈ probes j ↔ first M P S = 7 - b := by
  constructor
  · intro q
    exact leaf_outer k (jointSeparation M k) h.1 (a.terminal.leaf h)
      ⟨l.1,(adj_iff k h l).mp a.1⟩ s.free s.left s.right P ⟨p,(adj_iff k h q).mp a.1⟩
  intro m
  exact a.low_of_joint h p ⟨_,(betweenHits k h.1 p s.left m).1,separate M H P⟩

theorem Isolated.high_iff (a : Isolated i j) (k : Blue b)
    (h : H ∈ probes i) (l : L ∈ probes j) (s : Separates M H L S b)
    (p : AtEnd M b P) : P ∈ probes i ↔ first M P S = b := by
  rcases k with rfl|rfl
  · exact a.symm.low_iff (b := 4) (.inr rfl) l h ⟨l.1,h.1,s.free,s.right,s.left⟩ p
  exact a.symm.low_iff (b := 3) (.inl rfl) l h ⟨l.1,h.1,s.free,s.right,s.left⟩ p

theorem Isolated.generic_low (a : Isolated i j) (k : Blue b) (h : H ∈ probes i) :
    ∀ᶠ x in H, Both (pure x) j ∧
      ∀ L, AtEnd M (7 - b) L → (Red (first M (pure x) L) ↔ L ∈ probes j) := by
  apply (generic_neighbours k (jointSeparation M k) h.1).mono
  intro x e
  have all (L) (l : AtEnd M (7 - b) L) :
      Red (first M (pure x) L) ↔ L ∈ probes j := by
    have t : ∀ᶠ y in L, M.L x y = first M (pure x) L := read M (pure x) L
    constructor
    · intro r
      have m : L ∈ hitsAcross M b x := ⟨l,t.mono fun _ z ↦ z.symm ▸ r⟩
      rw [e] at m
      exact a.low_of_joint h l m.2
    intro g
    have m : L ∈ neighbours M b H := ⟨l,(adj_iff k h g).mp a.1⟩
    rw [← e] at m
    obtain ⟨_,r,z⟩ := (m.2.and t).exists
    exact z ▸ r
  refine ⟨?_,all⟩
  intro d r
  obtain ⟨P,f,g⟩ := UnsignedEnd.extremeProbe (M := M) (br k) r x
  let Q := (PageCover.Probe.U X).map P.val
  have y : first M (pure x) Q = d :=
    firstPureOfEventually ((EndColumn.read P x).mono fun _ z ↦ z.trans g)
  exact ⟨Q,(all Q (fun F ↦ f F)).mp (y.symm ▸ r),y⟩

theorem Isolated.generic_high (a : Isolated i j) (k : Blue b) (l : L ∈ probes j) :
    ∀ᶠ x in L, Both (pure x) i ∧
      ∀ H, AtEnd M b H → (Red (first M (pure x) H) ↔ H ∈ probes i) := by
  rcases k with rfl|rfl
  · exact a.symm.generic_low (b := 4) (.inr rfl) l
  exact a.symm.generic_low (b := 3) (.inl rfl) l

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
