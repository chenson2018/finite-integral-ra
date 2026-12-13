/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CommonMiddles
public import Solution.Theory.RA79.Chromatic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A finite cover for the ends of separated rectangles

The three finite tests in high_triangles/alignment/staircase.md supply
the hypothesis `StairRule`. Each ordered pair of distinct ordinary
colours then requires at most two low probes to cover its high probes.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ}

/-- Membership of a pair of sets, one in each probe, with all cross pairs red. -/
def Rectangle (M : code.Rep X) (H L : Ultrafilter X) :=
  ∀ᶠ p in (H : Filter X) ×ˢ (L : Filter X), Red (M.L p.1 p.2)

structure SeparatedPair (M : code.Rep X) (b : ℕ) where
  H : Ultrafilter X
  L : Ultrafilter X
  W : Ultrafilter X
  hi : AtEnd M b H
  lo : AtEnd M (7 - b) L
  mid : Escapes W
  left : first M H W = b
  right : first M L W = 7 - b

namespace SeparatedPair
variable {P Q T : SeparatedPair M b}

noncomputable def sign (P : SeparatedPair M b) := first M P.H P.L

theorem red (P : SeparatedPair M b) (k : Blue b) : Red P.sign :=
  (betweenHits k P.hi P.lo P.left P.right).1

def Misses (P Q : SeparatedPair M b) :=
  first M P.H Q.H = b ∧ first M Q.H P.H = b ∧
  first M P.L Q.L = 7 - b ∧ first M Q.L P.L = 7 - b

theorem blueJoint [Nonempty X] (k : Blue b) (h : ¬ Rectangle M P.H Q.L) :
    Joint M P.H Q.L (7 - b) := by
  let F := (P.H : Filter X) ×ˢ (Q.L : Filter X)
  let G := F ⊓ principal {p | ¬ Red (M.L p.1 p.2)}
  have bad : ∃ᶠ p in F, ¬ Red (M.L p.1 p.2) := by
    intro a
    exact h (a.mono fun _ t ↦ not_not.mp t)
  have ne : G.NeBot := frequently_iff_neBot.mp bad
  let D := Ultrafilter.of G
  have sub : (D : Filter _) ≤ F := (Ultrafilter.of_le G).trans inf_le_left
  refine ⟨D,Ultrafilter.eq_of_le (tendsto_fst.mono_left sub),
    Ultrafilter.eq_of_le (tendsto_snd.mono_left sub),?_⟩
  have blue : ∀ᶠ p : X × X in D, ¬ Red (M.L p.1 p.2) :=
    (Ultrafilter.of_le G) (mem_inf_principal.mpr (Eventually.of_forall fun _ a ↦ a))
  obtain ⟨U,test⟩ := uncovered M
  apply (blue.and (((P.hi U).prod_mk (Q.lo U)).filter_mono sub)).mono
  rintro ⟨x,y⟩ ⟨a,c,d⟩
  obtain ⟨p,w,f,g⟩ := test x y
  exact step M (br k) (flip M k ((c p w).resolve_left f)) ((d p w).resolve_left g) a

end SeparatedPair

/-- On three separated pairs with the indicated blue comparisons, the
last two signs are distinct. The finite tests give a stronger conclusion. -/
def StairRule (M : code.Rep X) (b : ℕ) :=
  ∀ P Q T : SeparatedPair M b, P.Misses Q → P.Misses T → Q.Misses T →
    Joint M P.H Q.L (7 - b) → Joint M P.H T.L (7 - b) →
    Joint M Q.H T.L (7 - b) → Q.sign ≠ T.sign

private theorem twoLows [Nonempty X] (k : Blue b) (rule : StairRule M b)
    (C : SeparatedPair M b → Prop)
    (miss : ∀ P Q, C P → C Q → P.Misses Q) :
    ∃ F : Finset (SeparatedPair M b), F.card ≤ 2 ∧
      ∀ P, C P → ∃ T ∈ F, Rectangle M P.H T.L := by
  classical
  by_cases h : ∃ Q T, C Q ∧ C T ∧ Q.sign = T.sign ∧ ¬ Rectangle M Q.H T.L
  · obtain ⟨Q,T,q,t,e,a⟩ := h
    refine ⟨{Q,T},(Finset.card_insert_le _ _).trans (by simp),fun P p ↦ ?_⟩
    by_cases c : Rectangle M P.H Q.L
    · exact ⟨Q,by simp,c⟩
    refine ⟨T,by simp,?_⟩
    by_contra d
    exact rule P Q T (miss P Q p q) (miss P T p t) (miss Q T q t)
      (SeparatedPair.blueJoint k c) (SeparatedPair.blueJoint k d) (SeparatedPair.blueJoint k a) e
  have one (r : ℕ) : ∃ F : Finset (SeparatedPair M b), F.card ≤ 1 ∧
      ∀ P, C P → P.sign = r → ∃ T ∈ F, Rectangle M P.H T.L := by
    by_cases a : ∃ T, C T ∧ T.sign = r
    · obtain ⟨T,t,v⟩ := a
      refine ⟨{T},by simp,fun P p u ↦ ⟨T,by simp,?_⟩⟩
      exact by_contradiction fun z ↦ h ⟨P,T,p,t,u.trans v.symm,z⟩
    exact ⟨∅,by simp,fun P p u ↦ (a ⟨P,p,u⟩).elim⟩
  obtain ⟨S,s,f⟩ := one 1
  obtain ⟨T,t,g⟩ := one 2
  refine ⟨S ∪ T,(Finset.card_union_le _ _).trans (by omega),fun P p ↦ ?_⟩
  rcases P.red k with u | u
  · obtain ⟨Q,a,c⟩ := f _ p u
    exact ⟨Q,Finset.mem_union_left _ a,c⟩
  obtain ⟨Q,a,c⟩ := g _ p u
  exact ⟨Q,Finset.mem_union_right _ a,c⟩


/-- A single list of low probes covers every high probe which participates
in a separated pair. Each covered probe has a red rectangle with its
selected partner. The dual statement follows by reversing blue. -/
theorem coverSeparated [Nonempty X] (k : Blue b) (rule : StairRule M b)
    {n : ℕ} (palette : Colourable M n) :
    ∃ F : Finset (SeparatedPair M b), F.card ≤ (n * n - n) * 2 ∧
      ∀ P : SeparatedPair M b, ∃ T ∈ F, Rectangle M P.H T.L := by
  classical
  obtain ⟨c,proper⟩ := palette
  have col (P : Ultrafilter X) : ∃ i, ∀ᶠ x in P, c x = i :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun x ↦ ⟨_,rfl⟩)
  choose f mem using col
  have diff (P Q : Ultrafilter X) (r : Red (first M P Q)) : f P ≠ f Q := by
    obtain ⟨x,a,h⟩ := ((mem P).and (read M P Q)).exists
    obtain ⟨y,g,j⟩ := ((mem Q).and h).exists
    exact fun e ↦ proper x y (j.symm ▸ r) (a.trans (e.trans g.symm))
  let C (i : Fin n × Fin n) (P : SeparatedPair M b) :=
    f P.H = i.1 ∧ f P.L = i.2
  have misses (i) (P Q : SeparatedPair M b) (p : C i P) (q : C i Q) : P.Misses Q :=
    ⟨(Q.hi.colour _).resolve_left fun r ↦ diff _ _ r (p.1.trans q.1.symm),
      (P.hi.colour _).resolve_left fun r ↦ diff _ _ r (q.1.trans p.1.symm),
      (Q.lo.colour _).resolve_left fun r ↦ diff _ _ r (p.2.trans q.2.symm),
      (P.lo.colour _).resolve_left fun r ↦ diff _ _ r (q.2.trans p.2.symm)⟩
  choose S size cov using fun i ↦ twoLows k rule (C i) (misses i)
  let D := (Finset.univ : Finset (Fin n)).offDiag
  refine ⟨D.biUnion S,?_,fun P ↦ ?_⟩
  · calc
      _ ≤ ∑ i ∈ D, (S i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ D, 2 := Finset.sum_le_sum fun i _ ↦ size i
      _ = _ := by simp [D,Finset.offDiag_card]
  · have a : (f P.H,f P.L) ∈ D :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,diff _ _ (P.red k)⟩
    obtain ⟨T,t,r⟩ := cov (f P.H,f P.L) P ⟨rfl,rfl⟩
    exact ⟨T,Finset.mem_biUnion.mpr ⟨_,a,t⟩,r⟩

theorem sixtyPartners [Nonempty X] (k : Blue b) (rule : StairRule M b) :
    ∃ F : Finset (SeparatedPair M b), F.card ≤ 60 ∧
      ∀ P : SeparatedPair M b, ∃ T ∈ F, Rectangle M P.H T.L :=
  coverSeparated k rule (six M)

end RACatalog.S0N2.RA79.PairSamples
