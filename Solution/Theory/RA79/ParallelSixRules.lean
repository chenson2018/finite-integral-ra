/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ClauseRules
public import Solution.Theory.RA79.CrossPartners

/-!
# Comparing separated pairs at foreign separators

The record of a pair relative to a base pair consists of two flags and
two red signs. Each flag specifies which of two columns receives that sign.
The flags cannot both vanish. Equal records force both comparisons between
corresponding endpoints to be blue, which is impossible for independent
parallel pairs.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.ParallelSix
open Deletion

structure Edge {X : Type*} (M : code.Rep X) (b : ℕ) where
  H : Ultrafilter X
  L : Ultrafilter X
  W : Ultrafilter X
  sep : Separates M H L W b

variable {X : Type*} {M : code.Rep X} {b x y : ℕ} {P Q O : Edge M b}

/-- Neither crossing is reciprocal and at least one mark at the other
separator is blue. The last condition is directional. -/
def Apart (P Q : Edge M b) : Prop :=
  ¬ (Red (first M P.H Q.L) ∧ Red (first M Q.L P.H)) ∧
  ¬ (Red (first M Q.H P.L) ∧ Red (first M P.L Q.H)) ∧
  ¬ (Red (first M P.H Q.W) ∧ Red (first M P.L Q.W))

namespace Apart

theorem high (a : Apart P O) (k : Blue b) : first M P.H O.W ≠ b :=
  fun t ↦ a.1 (betweenHits k P.sep.hi O.sep.lo t O.sep.right)

theorem low (a : Apart P O) (k : Blue b) : first M P.L O.W ≠ 7 - b :=
  fun t ↦ a.2.1 (betweenHits k O.sep.hi P.sep.lo O.sep.left t)

/-- The foreign separator has at least one mark pointing back toward its endpoint. -/
theorem marks (a : Apart P O) (k : Blue b)
    (p : first M P.H O.W ≠ 7 - b) (q : first M P.L O.W ≠ b) : False := by
  have h := (mark_cases M P.H k O.sep.free).resolve_right
    (fun t ↦ t.elim (a.high k) p)
  have l := (mark_cases M P.L k O.sep.free).resolve_right
    (fun t ↦ t.elim q (a.low k))
  exact a.2.2 ⟨h,l⟩

end Apart

theorem highHit (k : Blue b) (P O : Edge M b) (t : first M P.H O.W = 7 - b) :
    Red (first M P.H O.H) := opposite_marks k O.sep.hi t O.sep.left

theorem lowHit (k : Blue b) (P O : Edge M b) (t : first M P.L O.W = b) :
    Red (first M P.L O.L) :=
  opposite_marks (br k) O.sep.lo (by rwa [bd k]) O.sep.right

theorem noHighBlue (k : Blue b) (P O : Edge M b) (t : first M P.H O.W = 7 - b) :
    first M P.H O.H = b → False := rb (highHit k P O t) k

theorem noLowBlue (k : Blue b) (P O : Edge M b) (t : first M P.L O.W = b) :
    first M P.L O.L = 7 - b → False := rb (lowHit k P O t) (br k)

noncomputable def highColumn (O P : Edge M b) :=
  if first M P.H O.W = 7 - b then O.H else O.W

noncomputable def lowColumn (O P : Edge M b) :=
  if first M P.L O.W = b then O.L else O.W

theorem highRed (k : Blue b) (a : Apart P O) : Red (first M P.H (highColumn O P)) := by
  unfold highColumn
  split
  · exact highHit k P O ‹_›
  exact (mark_cases M P.H k O.sep.free).resolve_right fun t ↦ t.elim (a.high k) ‹_›

theorem lowRed (k : Blue b) (a : Apart P O) : Red (first M P.L (lowColumn O P)) := by
  unfold lowColumn
  split
  · exact lowHit k P O ‹_›
  exact (mark_cases M P.L k O.sep.free).resolve_right fun t ↦ t.elim ‹_› (a.low k)

/-- Red label 2 is the negative sign and precedes label 1. -/
def rank (flags x y : ℕ) := 4 * flags + 2 * (2 - x) + (2 - y)

noncomputable def key (O P : Edge M b) : ℕ :=
  rank ((if first M P.H O.W = 7 - b then 1 else 0) + (if first M P.L O.W = b then 2 else 0))
    (first M P.H (highColumn O P)) (first M P.L (lowColumn O P))

private theorem common {A B C : Ultrafilter X} (r : Red (first M A C))
    (e : first M A C = first M B C) (u : Red (first M A B)) : False := by
  have t := triangle M A B C
  rw [← e] at t
  obtain ⟨x,y⟩ := red_cycle u r r t
  exact Rules.neqR u (x.trans y)

private theorem rank_injective {i j v w : ℕ} (hx : Red x) (hy : Red y)
    (hv : Red v) (hw : Red w) (eq : rank i x y = rank j v w) :
    i = j ∧ x = v ∧ y = w := by
  have hx' : 1 ≤ x ∧ x ≤ 2 := by unfold Red at hx; omega
  have hy' : 1 ≤ y ∧ y ≤ 2 := by unfold Red at hy; omega
  have hv' : 1 ≤ v ∧ v ≤ 2 := by unfold Red at hv; omega
  have hw' : 1 ≤ w ∧ w ≤ 2 := by unfold Red at hw; omega
  clear hx hy hv hw
  unfold rank at eq
  omega

private theorem flags {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (eq : (if a then 1 else 0) + (if b then 2 else 0) =
      (if c then 1 else 0) + (if d then 2 else 0)) : (a ↔ c) ∧ (b ↔ d) := by
  split_ifs at eq <;> simp_all

theorem distinct (k : Blue b) (p : Apart P O) (q : Apart Q O) (a : Apart P Q) :
    key O P ≠ key O Q := by
  intro eq
  have hp := highRed k p
  have lp := lowRed k p
  have hq := highRed k q
  have lq := lowRed k q
  unfold key at eq
  obtain ⟨e,u,v⟩ := rank_injective hp lp hq lq eq
  obtain ⟨h,l⟩ := flags e
  have he : highColumn O P = highColumn O Q := by simp only [highColumn,h]
  have le : lowColumn O P = lowColumn O Q := by simp only [lowColumn,l]
  rw [← he] at u
  rw [← le] at v
  exact a.marks k (fun m ↦ common hp u (highHit k P Q m))
    (fun m ↦ common lp v (lowHit k P Q m))

theorem tag1 (k : Blue b) (O P : Edge M b) (r : Red y)
    (a : first M P.H O.W = 7 - b) (c : first M P.H O.H = x) (d : first M P.L O.W = y) :
    key O P = rank 1 x y := by
  simp [key,highColumn,lowColumn,a,c,d,rb r k]

theorem tag2 (k : Blue b) (O P : Edge M b) (r : Red x)
    (a : first M P.H O.W = x) (c : first M P.L O.W = b) (d : first M P.L O.L = y) :
    key O P = rank 2 x y := by
  simp [key,highColumn,lowColumn,a,c,d,rb r (br k)]

theorem tag3 (O P : Edge M b) (a : first M P.H O.W = 7 - b) (c : first M P.H O.H = x)
    (d : first M P.L O.W = b) (e : first M P.L O.L = y) :
    key O P = rank 3 x y := by
  simp [key,highColumn,lowColumn,a,c,d,e]

theorem wrongOrder {i j m n : ℕ} (h : i < j) (p : i = m) (q : j = n) (e : n ≤ m) : False :=
  (Nat.not_lt.mpr e) (p ▸ q ▸ h)

end RACatalog.S0N2.RA79.PairSamples.ParallelSix
