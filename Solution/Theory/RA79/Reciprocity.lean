/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossSeparation

/-!
# Reciprocity across the two ends

This file gives the reductions of `high_triangles/rectangle/reciprocity.md`.
The individual conflict checks are hypotheses in `ReciprocityTests`.
No separation is assumed for a pair known only to be jointly red.
The result `ReciprocityTests.jointSeparation` provides the hypothesis
of `crossTable` and the subsequent graph constructions.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H L N W A B S T : Ultrafilter X}

/-- The first partner test in hidden/partners.md. -/
def HiddenPartners (M : code.Rep X) :=
  ∀ {b d H L W A B S T}, Blue b → Red d → HiddenPair M H L W b d →
    Separates M H A S b → Separates M B L T b →
    first M A H = d ∧ first M B L = 3 - d ∧ first M A W = b ∧ first M B W = 7 - b

/-- Consequence of the sign test used in the second partner test. -/
def OppositeSign (M : code.Rep X) :=
  ∀ {b d H L W N V}, Blue b → Red d → AtEnd M b H →
    Conditional M H L W b d → Conditional M H N V b (3 - d) →
    first M H L = 7 - b → first M H N = 3 - d

structure HiddenTests (M : code.Rep X) : Prop extends PartnerTests M where
  /-- sign.md, with the hit already known. -/
  sign : ∀ {b d H L W N V}, Blue b → Red d → AtEnd M b H →
    Conditional M H L W b d → Conditional M H N V b (3 - d) →
    first M H L = 7 - b → first M H N = d → False
  /-- hidden/partners.md, first test. -/
  partners₀ : HiddenPartners M
  /-- hidden/partners.md, second test. Retain just the entries used in exclude. -/
  partners₁ : HiddenPartners M → OppositeSign M →
    ∀ {b d H L W A B S T}, Blue b → Red d → HiddenPair M H L W b d →
      Separates M H A S b → Separates M B L T b →
      first M H A = d ∧ first M L B = 3 - d ∧ first M W H = d ∧
      first M W L = 3 - d ∧ first M L S = 3 - d
  /-- hidden/exclude.md -/
  exclude : MismatchRule M → ∀ {b d H L W A B S T}, Blue b → Red d →
    HiddenPair M H L W b d → Separates M H A S b → Separates M B L T b →
    first M H A = d → first M A H = d → first M B L = 3 - d → first M L B = 3 - d →
    first M W H = d → first M W L = 3 - d → first M L S = 3 - d → False

theorem HiddenTests.oppositeSign (t : HiddenTests M) : OppositeSign M := by
  intro b d H L W N V k s h c u miss
  have hit := (t.either k s h c u).resolve_left fun r ↦ rb r (br k) miss
  have ne : first M H N ≠ d := t.sign k s h c u miss
  unfold Red at hit s
  omega

theorem PartnerTests.left (t : PartnerTests M) (sep : ReciprocalSeparation M)
    (k : Blue b) (h : AtEnd M b H) : ∃ A S, Separates M H A S b := by
  obtain ⟨A,a,r,s⟩ := t.partner sep k h
  exact ⟨A,sep k h a r s⟩

theorem PartnerTests.right (t : PartnerTests M) (sep : ReciprocalSeparation M)
    (k : Blue b) (l : AtEnd M (7 - b) L) : ∃ B T, Separates M B L T b := by
  obtain ⟨B,g,r,s⟩ := t.partner sep (br k) l
  rw [bd k] at g
  exact ⟨B,sep k g l s r⟩

/-- At least one ordered comparison detects every joint red comparison. -/
theorem HiddenTests.detect (t : HiddenTests M) (sep : ReciprocalSeparation M)
    (k : Blue b) (h : AtEnd M b H) (l : AtEnd M (7 - b) L) (j : JointRed M H L) :
    Red (first M H L) ∨ Red (first M L H) := by
  by_contra! no
  obtain ⟨d,s,e⟩ := j
  obtain ⟨W,w⟩ := hiddenPair k s h l e ((l.colour H).resolve_left no.1)
    ((h.colour L).resolve_left no.2)
  obtain ⟨A,S,p⟩ := t.left sep k h
  obtain ⟨B,T,q⟩ := t.right sep k l
  obtain ⟨ah,bl,_,_⟩ := t.partners₀ k s w p q
  obtain ⟨ha,lb,wh,wl,ls⟩ := t.partners₁ t.partners₀ t.oppositeSign k s w p q
  exact t.exclude t.mismatch k s w p q ha ah bl lb wh wl ls

/-- The two tests on a coupled red path can use the same coupling.
The first test additionally uses detection on a companion of L. -/
structure ReciprocityTests (M : code.Rep X) : Prop extends HiddenTests M, SeparationTests M where
  /-- forced.md, only the branch where L misses H. -/
  forced : ∀ {b d H L N V Z A B S T}, Blue b → Red d → OneWay M H L b d →
    Escapes Z → JointPath M H L Z (7 - b) d →
    Separates M H A S b → Separates M B L T b →
    Conditional M H N V b (3 - d) → first M H N = 7 - b → False
  /-- hidden/negative.md -/
  negative : ∀ {b d H L N V Z B S T J F}, Blue b → Red d → OneWay M H L b d →
    Escapes Z → JointPath M H L Z (7 - b) d →
    Conditional M H N V b (3 - d) → Separates M B L S b → Separates M H N T b →
    Conditional M L J F (7 - b) (3 - d) →
    (Red (first M L J) ∨ Red (first M J L)) →
    first M H N = 3 - d ∧ first M N H = d
  /-- hidden/positive.md -/
  positive : ∀ {b d H L N Z B S T}, Blue b → Red d → OneWay M H L b d →
    Escapes Z → JointPath M H L Z (7 - b) d →
    Separates M B L S b → Separates M H N T b →
    first M H N = 3 - d → first M N H = d → False

namespace ReciprocityTests

/-- The two path tests exclude a reciprocal conditional companion of
the opposite sign, even when its ordered sign is unknown. -/
theorem noCompanion (t : ReciprocityTests M) (k : Blue b) (s : Red d)
    (o : OneWay M H L b d) (c : Conditional M H N W b (3 - d))
    (p : Separates M H N T b) : False := by
  obtain ⟨B,S,q⟩ := t.right t.separated k o.lo
  obtain ⟨Z,z,m⟩ := o.path k s
  obtain ⟨J,F,f⟩ := conditional (M := M) L (br k) (rr s)
  have det := t.detect t.separated (br k) o.lo f.mixed.lo ⟨_,rr s,f.mixed.hl⟩
  obtain ⟨a,g⟩ := t.negative k s o z m c q p f det
  exact t.positive k s o z m q p a g

/-- Any separated partner of a source of a one-way hit receives
the sign of the hit. Otherwise it is an opposite conditional companion
by taking the target constant. -/
theorem partnerSign (t : ReciprocityTests M) (k : Blue b) (s : Red d)
    (o : OneWay M H L b d) (p : Separates M H A S b) : first M H A = d := by
  by_contra ne
  have r := (p.hits k).1
  have e : first M H A = 3 - d := by unfold Red at r s; omega
  obtain ⟨V,c⟩ := conditionalOfFirst k (rr s) p.lo e
  exact t.noCompanion k s o c p

/-- The one-sign rule follows from the two path tests and existence of
a partner. This avoids a separate enumeration of ordinary profiles. -/
theorem unilateral (t : ReciprocityTests M) (k : Blue b) (s : Red d)
    (o : OneWay M H L b d) (u : OneWay M H N b (3 - d)) : False := by
  obtain ⟨A,S,p⟩ := t.left t.separated k o.hi
  have := (t.partnerSign k s o p).symm.trans (t.partnerSign k (rr s) u p)
  unfold Red at s
  omega

/-- If the hit to L is one-way, every opposite conditional companion
is reciprocal. Neither of its ordered signs is prescribed at this step. -/
theorem companion (t : ReciprocityTests M) (k : Blue b) (s : Red d)
    (o : OneWay M H L b d) (c : Conditional M H N W b (3 - d)) :
    Red (first M H N) ∧ Red (first M N H) := by
  obtain ⟨A,S,p⟩ := t.left t.separated k o.hi
  obtain ⟨B,T,q⟩ := t.right t.separated k o.lo
  have hit : Red (first M H N) := by
    obtain ⟨Z,z,m⟩ := o.path k s
    exact (c.mixed.lo.colour H).resolve_right (t.forced k s o z m p q c)
  refine ⟨hit,?_⟩
  by_cases same : first M H N = d
  · exact t.mismatch k (rr s) o.hi c (by rwa [rd s])
  have f : first M H N = 3 - d := by unfold Red at hit s; omega
  exact (o.hi.colour N).resolve_right fun miss ↦
    t.unilateral k s o ⟨o.hi,c.mixed.lo,f,miss⟩

theorem noOneWay (t : ReciprocityTests M) (k : Blue b) (s : Red d)
    (o : OneWay M H L b d) : False := by
  obtain ⟨N,V,c⟩ := conditional (M := M) H k (rr s)
  obtain ⟨r,u⟩ := t.companion k s o c
  obtain ⟨T,p⟩ := t.separated k o.hi c.mixed.lo r u
  exact t.noCompanion k s o c p

theorem reverseHit (t : ReciprocityTests M) (k : Blue b)
    (h : AtEnd M b H) (l : AtEnd M (7 - b) L) (r : Red (first M H L)) :
    Red (first M L H) :=
  (h.colour L).resolve_right fun e ↦ t.noOneWay k r ⟨h,l,rfl,e⟩

theorem reciprocal (t : ReciprocityTests M) (k : Blue b)
    (h : AtEnd M b H) (l : AtEnd M (7 - b) L) (j : JointRed M H L) :
    Red (first M H L) ∧ Red (first M L H) := by
  rcases t.detect t.separated k h l j with a|a
  · exact ⟨a,t.reverseHit k h l a⟩
  exact ⟨t.reverseHit (br k) l (by rwa [bd k]) a,a⟩

theorem jointSeparation (t : ReciprocityTests M) (k : Blue b) : JointSeparation M b := by
  intro H L h l j
  obtain ⟨a,c⟩ := t.reciprocal k h l j
  obtain ⟨W,w⟩ := t.separated k h l a c
  exact ⟨W,w.free,w.left,w.right⟩

end ReciprocityTests
end RACatalog.S0N2.RA79.PairSamples
