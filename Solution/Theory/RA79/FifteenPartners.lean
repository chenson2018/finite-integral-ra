/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.UniformTails
public import Solution.Theory.RA79.Spread
public import Solution.Theory.RA79.EndDual
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Finite lists of opposite-end partners from tests on four pairs

The greedy argument is common to the two relations of interest.
For separated pairs we ask for a red rectangle between the first high
and the second low. For reciprocal pairs we ask for a red comparison
from either member of the first pair to its counterpart in the second.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X Y : Type*} {M : code.Rep X} {b : ℕ}

/-- The external exclusion uses only comparisons between the high
members in addition to the comparisons across the two ends. -/
def FourRule (M : code.Rep X) (b : ℕ) (A : Y → Ultrafilter X) (R : Y → Y → Prop) :=
  ∀ p : Fin 4 → Y, (∀ i j, first M (A (p i)) (A (p j)) = b) →
    ∃ i j, i < j ∧ R (p j) (p i)

private theorem greedyThree (A : Y → Ultrafilter X) (R : Y → Y → Prop)
    (rule : FourRule M b A R) (C : Y → Prop)
    (miss : ∀ x y, C x → C y → first M (A x) (A y) = b) :
    ∃ S : Finset Y, S.card ≤ 3 ∧ ∀ x, C x → ∃ y ∈ S, R x y := by
  classical
  by_contra! fail
  obtain ⟨p,a,_⟩ := fail ∅ (by simp)
  obtain ⟨q,c,u⟩ := fail {p} (by simp)
  obtain ⟨r,d,v⟩ := fail {p,q} ((Finset.card_insert_le _ _).trans (by simp))
  obtain ⟨s,e,w⟩ := fail {p,q,r} ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))
  let f : Fin 4 → Y := ![p,q,r,s]
  have mem (i) : C (f i) := by fin_cases i <;> first | exact a | exact c | exact d | exact e
  obtain ⟨i,j,lt,h⟩ := rule f (fun i j ↦ miss _ _ (mem i) (mem j))
  have h₁ := u p (by simp)
  have h₂ := v p (by simp)
  have h₃ := v q (by simp)
  have h₄ := w p (by simp)
  have h₅ := w q (by simp)
  have h₆ := w r (by simp)
  fin_cases i <;> fin_cases j <;>
    first
    | exact (by decide : ¬ _) lt
    | exact h₁ h
    | exact h₂ h
    | exact h₃ h
    | exact h₄ h
    | exact h₅ h
    | exact h₆ h

theorem fiveAtEnd [Nonempty X] (M : code.Rep X) (k : Blue b) :
    ∃ G : Finset X, ColoursOn M (Extreme M G b) 5 := by
  classical
  rcases k with rfl | rfl
  · obtain ⟨x,y,_,u⟩ := upperFive M
    exact ⟨{x,y},u⟩
  obtain ⟨x,y,_,u⟩ := upperFive (BlueDual.dual M)
  refine ⟨{x,y},?_⟩
  simp only [ColoursOn,Extreme,BlueDual.label] at u
  simpa only [ColoursOn,Extreme,BlueDual.dual,BlueDual.red,
    show BlueDual.swap 3 = 4 from rfl] using u

theorem fifteen [Nonempty X] (k : Blue b) (A : Y → Ultrafilter X) (R : Y → Y → Prop)
    (hi : ∀ y, AtEnd M b (A y)) (rule : FourRule M b A R) :
    ∃ S : Finset Y, S.card ≤ 15 ∧ ∀ x, ∃ y ∈ S, R x y := by
  classical
  obtain ⟨G,c,proper⟩ := fiveAtEnd M k
  have col (y : Y) : ∃ i, ∀ᶠ x in A y, c x = i :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun x ↦ ⟨_,rfl⟩)
  choose f mem using col
  have miss (i) (x y : Y) (p : f x = i) (q : f y = i) : first M (A x) (A y) = b := by
    apply ((hi y).colour _).resolve_left
    intro r
    obtain ⟨u,a,d,h⟩ := ((mem x).and ((hi x G).and (read M (A x) (A y)))).exists
    obtain ⟨v,g,t,j⟩ := ((mem y).and ((hi y G).and h)).exists
    exact proper _ _ d t (j.symm ▸ r) ((a.trans p).trans (g.trans q).symm)
  choose S size cov using fun i ↦ greedyThree A R rule (fun x ↦ f x = i) (miss i)
  refine ⟨Finset.univ.biUnion S,?_,fun x ↦ ?_⟩
  · calc
      _ ≤ ∑ i, (S i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 5, 3 := Finset.sum_le_sum fun i _ ↦ size i
      _ = _ := by simp
  obtain ⟨y,t,r⟩ := cov (f x) x rfl
  exact ⟨y,Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,t⟩,r⟩


structure ReciprocalPair (M : code.Rep X) (b : ℕ) where
  H : Ultrafilter X
  L : Ultrafilter X
  hi : AtEnd M b H
  lo : AtEnd M (7 - b) L
  forward : Red (first M H L)
  backward : Red (first M L H)

def ReciprocalPair.Hits (P Q : ReciprocalPair M b) :=
  Red (first M P.H Q.L) ∨ Red (first M P.L Q.H)

theorem fifteenHits [Nonempty X] (k : Blue b)
    (test : FourRule M b (ReciprocalPair.H (M := M) (b := b)) ReciprocalPair.Hits) :
    ∃ S : Finset (ReciprocalPair M b), S.card ≤ 15 ∧
      ∀ P : ReciprocalPair M b, ∃ Q ∈ S, P.Hits Q :=
  fifteen k _ _ ReciprocalPair.hi test

/-- The second test in high_triangles/alignment/fifteen.md excludes
joint blue comparisons below the diagonal of four separated pairs. -/
def FourRectangles (M : code.Rep X) (b : ℕ) :=
  ∀ p : Fin 4 → SeparatedPair M b, (∀ i j, first M (p i).H (p j).H = b) →
    ¬ ∀ i j, i < j → Joint M (p j).H (p i).L (7 - b)

theorem fifteenRectangles [Nonempty X] (k : Blue b) (test : FourRectangles M b) :
    ∃ S : Finset (SeparatedPair M b), S.card ≤ 15 ∧
      ∀ P : SeparatedPair M b, ∃ Q ∈ S, Rectangle M P.H Q.L := by
  apply fifteen k SeparatedPair.H (fun P Q ↦ Rectangle M P.H Q.L) SeparatedPair.hi
  intro p h
  by_contra! bad
  exact test p h fun i j lt ↦ SeparatedPair.blueJoint k (bad i j lt)

theorem fifteenTailPartners [Nonempty X] (k : Blue b) (test : FourRectangles M (7 - b)) :
    ∃ F : Finset (SeparatedPair M (7 - b)), F.card ≤ 15 ∧
      ∀ (H : Ultrafilter X) (a : ℕ), Red a →
        (∀ N W, Mixed M H N W b a → ∃ P : SeparatedPair M (7 - b), P.H = N) →
        ∃ S : ↥F → Set X, (∀ i, S i ∈ i.val.L) ∧ ∀ᶠ x in H, ∃ t, M.L x t = a ∧
          ∀ y, M.L x y = a → M.L t y = 7 - b → ∃ i, ∀ z ∈ S i, Red (M.L z y) := by
  obtain ⟨F,size,cov⟩ := fifteenRectangles (br k) test
  refine ⟨F,size,fun H a r sep ↦ uniformTails k r (fun i : ↥F ↦ i.val.L) ?_⟩
  intro N W m
  obtain ⟨P,rfl⟩ := sep N W m
  obtain ⟨Q,q,u⟩ := cov P
  exact ⟨⟨Q,q⟩,u.swap⟩

end RACatalog.S0N2.RA79.PairSamples
