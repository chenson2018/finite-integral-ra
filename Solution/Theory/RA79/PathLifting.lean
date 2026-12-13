/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossLeaf
public import Solution.Theory.RA79.PathRules
public import Solution.Theory.RA79.DirectedTenRules

/-!
# Induced paths of end probes

The parameter n counts vertices. A leaf and the probe two steps
away have comparable neighbourhoods. In particular, a conditional
companion of the leaf can replace its neighbour in any crossing test.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Deletion
variable {X : Type*} {M : code.Rep X} {b d n : ℕ} {p : ℕ → Ultrafilter X}
  {A Y Z U V P : Ultrafilter X}

structure ProbePath (M : code.Rep X) (b n : ℕ) (p : ℕ → Ultrafilter X) : Prop where
  high : ∀ i, i < n → i % 2 = 0 → AtEnd M b (p i)
  low : ∀ i, i < n → i % 2 = 1 → AtEnd M (7 - b) (p i)
  edge : ∀ i, i + 1 < n → JointRed M (p i) (p (i + 1))
  miss : ∀ i j, i + 1 < j → j < n → i % 2 ≠ j % 2 → ¬ JointRed M (p i) (p j)

theorem Leaf.subset (f : Leaf M b A) (k : Blue b) (y : AtEnd M (7 - b) Y)
    (z : AtEnd M b Z) (e : JointRed M A Y) (u : JointRed M Y Z) :
    neighbours M b A ⊆ neighbours M b Z := by
  intro Q q
  have g : Z ∈ neighbours M (7 - b) Y := ⟨by rwa [bd k],u⟩
  rw [f Y ⟨y,e⟩ Q q] at g
  exact ⟨q.1,g.2.symm⟩

theorem Leaf.sameSide (f : Leaf M b A) (k : Blue b) (a : AtEnd M b A)
    (y : AtEnd M (7 - b) Y) (z : AtEnd M b Z) (e : JointRed M A Y) (u : JointRed M Y Z) :
    first M A Z = b ∧ first M Z A = b := by
  have : Nonempty X := ⟨(read M A A).exists.choose⟩
  have no : ¬ JointRed M A Z := fun t ↦ jointRed_iff.mp t
    (comparable_neighbours k (jointSeparation M k) a z (f.subset k y z e u))
  exact ⟨PathTests.missing z no,PathTests.missing a (fun t ↦ no t.symm)⟩

theorem Leaf.misses (f : Leaf M b A) (k : Blue b) (y : AtEnd M (7 - b) Y)
    (e : JointRed M A Y) (r : Red d) (c : Mixed M A U V b d) (p : AtEnd M b P) :
    first M P Y = 7 - b ↔ first M P U = 7 - b := by
  have eq := f Y ⟨y,e⟩ U ⟨c.lo,_,r,c.hl⟩
  have a {L : Ultrafilter X} (l : AtEnd M (7 - b) L) :
      first M P L = 7 - b ↔ P ∉ neighbours M (7 - b) L := by
    constructor
    · exact fun t g ↦ rb (g.2.symm.redFirst k p l) (br k) t
    exact fun t ↦ PathTests.missing l fun j ↦ t ⟨by rwa [bd k],j.symm⟩
  rw [a y,a c.lo,eq]

theorem ProbePath.prefix (a : ProbePath M b n p) {m : ℕ} (s : m ≤ n) :
    ProbePath M b m p :=
  ⟨fun i t ↦ a.high i (t.trans_le s),fun i t ↦ a.low i (t.trans_le s),
    fun i t ↦ a.edge i (t.trans_le s),fun i j e t ↦ a.miss i j e (t.trans_le s)⟩

theorem ProbePath.signs (a : ProbePath M b n p) (k : Blue b) (h : 4 ≤ n)
    (f : Leaf M b (p 0)) : ∃ d, Red d ∧ first M (p 1) (p 2) = d ∧
      first M (p 2) (p 1) = 3 - d ∧ first M (p 2) (p 3) = d ∧ first M (p 3) (p 2) = 3 - d := by
  have : Nonempty X := ⟨(read M (p 0) (p 0)).exists.choose⟩
  have h0 := a.high 0 (by omega) rfl
  have h1 := a.low 1 (by omega) rfl
  have h2 := a.high 2 (by omega) rfl
  have h3 := a.low 3 (by omega) rfl
  have e01 := a.edge 0 (by omega)
  have e12 := a.edge 1 (by omega)
  have e23 := a.edge 2 (by omega)
  have sub := f.subset k h1 h2 e01 e12
  obtain ⟨_,_,r,u,v⟩ := leaf_signs k (jointSeparation M k) h0 h2 f sub
    (Q := p 3) ⟨h3,e23⟩ (fun e ↦ a.miss 0 3 (by decide) (by omega) (by decide) e.2)
  have s := e12.redFirst (br k) h1 (by rwa [bd k])
  have t := e23.symm.redFirst (br k) h3 (by rwa [bd k])
  have w := v (p 1) ⟨h1,e01⟩
  have x := w _ ((separate M (p 1) (p 2)).revRed s)
  have y := u _ ((separate M (p 3) (p 2)).revRed t)
  exact ⟨_,rr r,by rw [← x,rd s],by rw [rd r]; exact w _ (separate M _ _),
    u _ (separate M _ _),by rw [← y,rd t]⟩

end RACatalog.S0N2.RA79.PairSamples
