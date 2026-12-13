/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.DirectedRules
public import Solution.Theory.RA79.PathSeven
public import Solution.Theory.RA79.PathEight
public import Solution.Theory.RA79.PathNine

/-!
# Orienting a chordless cycle of length at least eight

Extend the list of probes periodically. The seven-vertex test excludes
equal signs on each edge. The eight- and nine-vertex tests exclude
changes of direction at each vertex.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Deletion
variable {X : Type*} {M : code.Rep X} {b n d : ℕ} {p : Fin n → Ultrafilter X}

/-- One forward step, including the step from the last vertex to the first. -/
def cycleStep (n i j : ℕ) := i + 1 = j ∨ i + 1 = n ∧ j = 0

/-- Only pairs on opposite sides are tested for chords. -/
structure ChordlessPattern (M : code.Rep X) (b n : ℕ) (p : Fin n → Ultrafilter X) : Prop where
  even : n % 2 = 0
  size : 8 ≤ n
  ends : ∀ i, AtEnd M (directedEnd b i.val) (p i)
  edges : ∀ i j, i.val % 2 ≠ j.val % 2 →
    (JointRed M (p i) (p j) ↔ cycleStep n i.val j.val ∨ cycleStep n j.val i.val)

namespace ChordlessPattern

variable (a : ChordlessPattern M b n p)

def point (i : ℕ) := p ⟨i % n,Nat.mod_lt i (by have := a.size; omega)⟩

theorem period (i : ℕ) : a.point (i + n) = a.point i := by
  simp [point]

theorem atIndex (i : Fin n) : a.point i.val = p i := by
  simp [point,Nat.mod_eq_of_lt i.isLt]

theorem ended (i : ℕ) : AtEnd M (directedEnd b i) (a.point i) := by
  have f := a.ends ⟨i % n,Nat.mod_lt i (by have := a.size; omega)⟩
  simpa only [point,directedEnd,Nat.mod_mod_of_dvd i (Nat.dvd_of_mod_eq_zero a.even)] using f

private theorem rightEnd (k : Blue b) (i : ℕ) : Blue (directedEnd b i) := by
  unfold directedEnd
  split
  · exact k
  exact br k

theorem atEven (i t : ℕ) (e : t % 2 = 0) :
    AtEnd M (directedEnd b i) (a.point (i + t)) := by
  have f := a.ended (i + t)
  rwa [show directedEnd b (i + t) = directedEnd b i by
    unfold directedEnd; rw [show (i + t) % 2 = i % 2 by omega]] at f

theorem atOdd (k : Blue b) (i t : ℕ) (e : t % 2 = 1) :
    AtEnd M (7 - directedEnd b i) (a.point (i + t)) := by
  have f := a.ended (i + t)
  rwa [show directedEnd b (i + t) = 7 - directedEnd b i by
    unfold directedEnd; unfold Blue at k; split_ifs <;> omega] at f

theorem across (i t : ℕ) (e : t % 2 = 1) (small : t < n) :
    JointRed M (a.point i) (a.point (i + t)) ↔ t = 1 ∨ t + 1 = n := by
  have pos : 0 < n := by omega
  have m := a.edges ⟨i % n,Nat.mod_lt _ pos⟩ ⟨(i + t) % n,Nat.mod_lt _ pos⟩
    (by simp only [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero a.even)]; omega)
  refine m.trans ?_
  change cycleStep n (i % n) ((i + t) % n) ∨ cycleStep n ((i + t) % n) (i % n) ↔ _
  rw [← Nat.mod_add_mod]
  have h := Nat.mod_lt i pos
  unfold cycleStep
  by_cases u : i % n + t < n
  · rw [Nat.mod_eq_of_lt u]; omega
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt u),Nat.mod_eq_of_lt (show i % n + t - n < n by omega)]
  omega

theorem edge (i : ℕ) : JointRed M (a.point i) (a.point (i + 1)) :=
  (a.across i 1 rfl (by have := a.size; omega)).mpr (.inl rfl)

theorem miss (i t : ℕ) (e : t % 2 = 1) (lo : 1 < t) (hi : t + 1 < n) :
    ¬ JointRed M (a.point i) (a.point (i + t)) :=
  fun j ↦ (a.across i t e (by omega)).mp j |>.elim (by omega) (by omega)

theorem red (k : Blue b) (i : ℕ) :
    Red (first M (a.point i) (a.point (i + 1))) ∧ Red (first M (a.point (i + 1)) (a.point i)) :=
  (ReciprocityTests.checked M).reciprocal (rightEnd k i) (a.ended i) (a.atOdd k i 1 rfl) (a.edge i)

theorem noParallel (k : Blue b) (i : ℕ) :
    first M (a.point (i + 1)) (a.point (i + 2)) ≠ first M (a.point (i + 2)) (a.point (i + 1)) := by
  have size := a.size
  intro u
  exact PathTests.seven (rightEnd k i) (a.red k (i + 1)).1
    (a.ended i) (a.atOdd k i 1 rfl) (a.atEven i 2 rfl) (a.atOdd k i 3 rfl)
    (a.atEven i 4 rfl) (a.atOdd k i 5 rfl) (a.atEven i 6 rfl)
    (a.edge i) (a.miss i 3 rfl (by decide) (by omega)) (a.miss i 5 rfl (by decide) (by omega))
    (a.edge (i + 1)) (a.miss (i + 1) 3 rfl (by decide) (by omega))
    (a.miss (i + 1) 5 rfl (by decide) (by omega))
    (a.edge (i + 2)) (a.miss (i + 2) 3 rfl (by decide) (by omega))
    (a.edge (i + 3)) (a.miss (i + 3) 3 rfl (by decide) (by omega))
    (a.edge (i + 4)) (a.edge (i + 5)) rfl u.symm

theorem reverse (k : Blue b) (i : ℕ) :
    first M (a.point (i + 1)) (a.point i) = 3 - first M (a.point i) (a.point (i + 1)) := by
  have s := a.size
  have h := a.noParallel k (i + n - 1)
  rw [show i + n - 1 + 1 = i + n by omega,show i + n - 1 + 2 = i + 1 + n by omega,
    a.period,a.period] at h
  have t := a.red k i
  unfold Red at t
  omega

private theorem turnEight (k : Blue b) (n8 : n = 8) (i : ℕ) (r : Red d)
    (f : first M (a.point i) (a.point (i + 1)) = d)
    (g : first M (a.point (i + 1)) (a.point (i + 2)) = 3 - d) : False := by
  have u := a.reverse k i
  have v := a.reverse k (i + 1)
  rw [f] at u
  rw [g,rd r] at v
  have m3 (j) := a.miss j 3 rfl (by decide) (by omega)
  have m5 (j) := a.miss j 5 rfl (by decide) (by omega)
  have e := (a.across i 7 rfl (by omega)).mpr (.inr n8.symm)
  exact PathTests.eight (rightEnd k i) r
    (a.ended i) (a.atOdd k i 1 rfl) (a.atEven i 2 rfl) (a.atOdd k i 3 rfl)
    (a.atEven i 4 rfl) (a.atOdd k i 5 rfl) (a.atEven i 6 rfl) (a.atOdd k i 7 rfl)
    (a.edge i) (m3 i) (m5 i) e
    (a.edge (i + 1)) (m3 (i + 1)) (m5 (i + 1))
    (a.edge (i + 2)) (m3 (i + 2)) (m5 (i + 2))
    (a.edge (i + 3)) (m3 (i + 3))
    (a.edge (i + 4)) (m3 (i + 4)) (a.edge (i + 5)) (a.edge (i + 6)) f u v g

private theorem turnLong (k : Blue b) (n8 : 8 < n) (i : ℕ) (r : Red d)
    (f : first M (a.point (i + 3)) (a.point (i + 4)) = d)
    (g : first M (a.point (i + 4)) (a.point (i + 5)) = 3 - d) : False := by
  have u := a.reverse k (i + 3)
  have v := a.reverse k (i + 4)
  rw [f] at u
  rw [g,rd r] at v
  have m3 (j) := a.miss j 3 rfl (by decide) (by omega)
  have m5 (j) := a.miss j 5 rfl (by decide) (by omega)
  have m7 (j) := a.miss j 7 rfl (by decide) (by omega)
  exact PathTests.nine (rightEnd k i) r
    (a.ended i) (a.atOdd k i 1 rfl) (a.atEven i 2 rfl) (a.atOdd k i 3 rfl)
    (a.atEven i 4 rfl) (a.atOdd k i 5 rfl) (a.atEven i 6 rfl) (a.atOdd k i 7 rfl)
    (a.atEven i 8 rfl)
    (a.edge i) (m3 i) (m5 i) (m7 i)
    (a.edge (i + 1)) (m3 (i + 1)) (m5 (i + 1)) (m7 (i + 1))
    (a.edge (i + 2)) (m3 (i + 2)) (m5 (i + 2))
    (a.edge (i + 3)) (m3 (i + 3)) (m5 (i + 3))
    (a.edge (i + 4)) (m3 (i + 4))
    (a.edge (i + 5)) (m3 (i + 5)) (a.edge (i + 6)) (a.edge (i + 7)) f u v g

theorem next (k : Blue b) (i : ℕ) :
    first M (a.point (i + 1)) (a.point (i + 2)) = first M (a.point i) (a.point (i + 1)) := by
  have s := a.size
  have r := (a.red k i).1
  have t : Red (first M (a.point (i + 1)) (a.point (i + 2))) := (a.red k (i + 1)).1
  by_contra ne
  have g : first M (a.point (i + 1)) (a.point (i + 2)) =
      3 - first M (a.point i) (a.point (i + 1)) := by unfold Red at r t; omega
  by_cases n8 : n = 8
  · exact a.turnEight k n8 i r rfl g
  have h := a.turnLong k (by omega) (i + n - 3) r
  rw [show i + n - 3 + 3 = i + n by omega,show i + n - 3 + 4 = i + 1 + n by omega,
    show i + n - 3 + 5 = i + 2 + n by omega,a.period,a.period,a.period] at h
  exact h rfl g

theorem constant (k : Blue b) (i : ℕ) :
    first M (a.point i) (a.point (i + 1)) = first M (a.point 0) (a.point 1) := by
  induction i with
  | zero => rfl
  | succ i ih => exact (a.next k i).trans ih

private theorem stepPoint (i j : Fin n) (s : cycleStep n i.val j.val) :
    a.point (i.val + 1) = p j := by
  rcases s with h|⟨u,v⟩
  · rw [h,a.atIndex]
  rw [show i.val + 1 = j.val + n by omega,a.period,a.atIndex]

include a in
theorem directed (k : Blue b) : ∃ d, Red d ∧ DirectedPattern M b d n true p := by
  refine ⟨_,(a.red k 0).1,a.ends,fun i j diff ↦ ?_⟩
  unfold directedLabel
  simp only [true_and]
  split
  · rename_i h
    have e := a.constant k i.val
    rwa [a.stepPoint i j h,a.atIndex] at e
  rename_i f
  split
  · rename_i h
    have e := a.reverse k j.val
    rwa [a.constant k,a.stepPoint j i h,a.atIndex] at e
  rename_i g
  exact PathTests.missing (a.ends j) (fun t ↦ ((a.edges i j diff).mp t).elim f g)

end ChordlessPattern
end RACatalog.S0N2.RA79.PairSamples

namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} {M : code.Rep X} {b n : ℕ}

/-- Number the vertices alternately f₀, g₀, f₁, g₁ and so on. Each gⱼ
meets just fⱼ and the next f in cyclic order, among the listed vertices. -/
def Chordless (f : Fin n → Vertex M b) (g : Fin n → Vertex M (7 - b)) :=
  ∀ i j, adj (f i) (g j) ↔ i = j ∨ cycleStep n j.val i.val

theorem Chordless.pattern (k : Blue b) {f : Fin n → Vertex M b}
    {g : Fin n → Vertex M (7 - b)} (c : Chordless f g) (size : 4 ≤ n) :
    ∃ p : Fin (2 * n) → Ultrafilter X, ChordlessPattern M b (2 * n) p := by
  choose H high using fun i ↦ inhabited (f i)
  choose L low using fun i ↦ inhabited (g i)
  let half (i : Fin (2 * n)) : Fin n := ⟨i.val / 2,by omega⟩
  let p (i : Fin (2 * n)) := if i.val % 2 = 0 then H (half i) else L (half i)
  have e (i j : Fin n) : JointRed M (H i) (L j) ↔ i = j ∨ cycleStep n j.val i.val :=
    (adj_iff k (high i) (low j)).symm.trans (c i j)
  refine ⟨p,by omega,by omega,?_,?_⟩
  · intro i
    unfold directedEnd p
    split
    · exact (high _).1
    exact (low _).1
  intro i j diff
  unfold p
  by_cases h : i.val % 2 = 0
  · rw [ite_eq_left h,ite_eq_right (show j.val % 2 ≠ 0 by omega),e,Fin.ext_iff]
    unfold half cycleStep
    dsimp
    omega
  rw [ite_eq_right h,ite_eq_left (show j.val % 2 = 0 by omega)]
  rw [show JointRed M (L (half i)) (H (half j)) ↔ JointRed M (H (half j)) (L (half i))
    from ⟨JointRed.symm,JointRed.symm⟩,e,Fin.ext_iff]
  unfold half cycleStep
  dsimp
  omega

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
