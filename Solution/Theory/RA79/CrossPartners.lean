/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossWitness

/-!
# From the conditional companion tests to partners at every end probe

The hypotheses below refer to the external tests in
`high_triangles/rectangle` and the reciprocal separation argument
in `high_triangles/parallel/separated.md`. They are proof obligations.
The theorems combine them without assuming that every joint contact
is visible in one of the two sampling orders.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H L N W : Ultrafilter X}

def HasPartner (M : code.Rep X) (b : ℕ) (H : Ultrafilter X) :=
  ∃ L, AtEnd M (7 - b) L ∧ Red (first M H L) ∧ Red (first M L H)

/-- A separator on a particular pair. The two marks imply both ordered hits. -/
structure Separates (M : code.Rep X) (H L W : Ultrafilter X) (b : ℕ) : Prop where
  hi : AtEnd M b H
  lo : AtEnd M (7 - b) L
  free : Escapes W
  left : first M H W = b
  right : first M L W = 7 - b

theorem Separates.hits (a : Separates M H L W b) (k : Blue b) :
    Red (first M H L) ∧ Red (first M L H) :=
  betweenHits k a.hi a.lo a.left a.right

structure OneWay (M : code.Rep X) (H L : Ultrafilter X) (b d : ℕ) : Prop where
  hi : AtEnd M b H
  lo : AtEnd M (7 - b) L
  forward : first M H L = d
  backward : first M L H = b

theorem OneWay.path (o : OneWay M H L b d) (k : Blue b) (s : Red d) :
    ∃ Z, Escapes Z ∧ JointPath M H L Z (7 - b) d :=
  crossingPath k s o.forward o.backward

/-- The conclusion of the reciprocal separation argument. -/
def ReciprocalSeparation (M : code.Rep X) :=
  ∀ {b H L}, Blue b → AtEnd M b H → AtEnd M (7 - b) L →
    Red (first M H L) → Red (first M L H) → ∃ T, Separates M H L T b

/-- The implication used for conditional comparisons in the hidden-pair test. -/
def MismatchRule (M : code.Rep X) :=
  ∀ {b d H N V}, Blue b → Red d → AtEnd M b H → Conditional M H N V b d →
    first M H N = 3 - d → Red (first M N H)

structure CompanionTests (M : code.Rep X) : Prop where
  /-- double_miss.md, assuming both outgoing comparisons blue. -/
  doubleMiss : ∀ {b d H L W N V}, Blue b → Red d → AtEnd M b H →
    Conditional M H L W b d → Conditional M H N V b (3 - d) →
    first M H L = 7 - b → first M H N = 7 - b →
    Red (first M L H) ∨ Red (first M N H)
  /-- hit.md after choosing the sign of a returning companion. -/
  hit : ∀ {b d H L W N V}, Blue b → Red d → AtEnd M b H →
    Conditional M H L W b d → Conditional M H N V b (3 - d) →
    first M H L = 7 - b → first M H N = 7 - b → Red (first M L H) → False
  /-- mismatch.md -/
  mismatch : MismatchRule M

theorem CompanionTests.either (t : CompanionTests M) (k : Blue b) (s : Red d)
    (h : AtEnd M b H) {V : Ultrafilter X}
    (c : Conditional M H L W b d) (u : Conditional M H N V b (3 - d)) :
    Red (first M H L) ∨ Red (first M H N) := by
  by_contra! no
  have f := (c.mixed.lo.colour H).resolve_left no.1
  have g := (u.mixed.lo.colour H).resolve_left no.2
  rcases t.doubleMiss k s h c u f g with r|r
  · exact t.hit k s h c u f g r
  exact t.hit k (rr s) h u (by rwa [rd s]) g f r

theorem CompanionTests.outgoing (t : CompanionTests M) (k : Blue b) (h : AtEnd M b H) :
    ∃ L, AtEnd M (7 - b) L ∧ Red (first M H L) := by
  obtain ⟨L,_,c⟩ := conditional (M := M) H k (show Red 1 from Or.inl rfl)
  obtain ⟨N,_,u⟩ := conditional (M := M) H k (show Red 2 from Or.inr rfl)
  rcases t.either k (Or.inl rfl) h c u with r|r
  · exact ⟨_,c.mixed.lo,r⟩
  exact ⟨_,u.mixed.lo,r⟩

/-- Cases 0 and 2 of parallel/turns.md and case 0 of parallel/incoming.md. -/
structure TurnTests (M : code.Rep X) : Prop where
  opposite : ∀ {b d A B C}, Blue b → Red d → OneWay M A B (7 - b) (3 - d) →
    OneWay M B C b d → HasPartner M b B
  same : ∀ {b d A B C}, Blue b → Red d → OneWay M A B (7 - b) d →
    OneWay M B C b d → ¬ HasPartner M (7 - b) C →
    ∃ K, AtEnd M b K ∧ first M A K = 3 - d ∧ first M K A = d
  incoming : ∀ {b d H L N V}, Blue b → Red d → OneWay M H L b d →
    ¬ HasPartner M (7 - b) L → Conditional M H N V b (3 - d) →
    first M H N = 7 - b → ∃ A, AtEnd M (7 - b) A ∧ Red (first M A H)

def IncidentSign (M : code.Rep X) (b : ℕ) (H : Ultrafilter X) (d : ℕ) :=
  ∀ L, AtEnd M (7 - b) L → (Red (first M H L) → first M H L = d) ∧
    (Red (first M L H) → first M L H = d)

/-- Common inputs for the three tests of partner_sign.md. -/
structure PartnerInstance (M : code.Rep X) (H L N V P T : Ultrafilter X) (b d : ℕ) : Prop where
  way : OneWay M H L b d
  alone : ¬ HasPartner M b H
  signs : IncidentSign M b H d
  companion : Conditional M H N V b (3 - d)
  miss : first M H N = 7 - b
  sep : Separates M P L T b

/-- Remaining tests from the argument for an unpaired source. -/
structure PartnerTests (M : code.Rep X) : Prop extends CompanionTests M, TurnTests M where
  /-- unpaired_sign.md, only the exclusion of two outgoing signs. -/
  singleSign : ∀ {b d H L N}, Blue b → Red d → AtEnd M b H → ¬ HasPartner M b H →
    AtEnd M (7 - b) L → AtEnd M (7 - b) N →
    first M H L = d → first M H N = 3 - d → False
  /-- unpaired_path.md -/
  unpairedPath : ∀ {b d A H L P N V K Q S T}, Blue b → Red d →
    OneWay M A H (7 - b) d → OneWay M H L b d → OneWay M L P (7 - b) d →
    ¬ HasPartner M b H → ¬ HasPartner M (7 - b) L →
    IncidentSign M b H d → IncidentSign M (7 - b) L d →
    Conditional M H N V b (3 - d) → first M H N = 7 - b →
    Separates M K A S b → Separates M P Q T b →
    first M A K = 3 - d → first M K A = d → False
  /-- partner_sign.md, tests 0, 1 and 2 -/
  partner₀ : ∀ {b d H L N V P T}, Blue b → Red d → PartnerInstance M H L N V P T b d →
    first M P L = d → first M L P = 3 - d → False
  partner₁ : ∀ {b d H L N V P T}, Blue b → Red d → PartnerInstance M H L N V P T b d →
    first M P L = 3 - d → first M L P = d → first M P H = b → False
  partner₂ : ∀ {b d H L N V P T}, Blue b → Red d → PartnerInstance M H L N V P T b d →
    first M P L = 3 - d → first M L P = d → first M H P = 3 - d → False
  /-- paired.md, applied only after the three signs are determined. -/
  paired : ∀ {b d H L N V P T}, Blue b → Red d → OneWay M H L b d →
    Conditional M H N V b (3 - d) → first M H N = 7 - b → Separates M P L T b →
    first M P L = 3 - d → first M P H = d → first M H P = b → False

theorem PartnerTests.missed (t : PartnerTests M) (k : Blue b) (s : Red d)
    (o : OneWay M H L b d) (u : ¬ HasPartner M b H)
    (c : Conditional M H N W b (3 - d)) : first M H N = 7 - b := by
  apply (c.mixed.lo.colour H).resolve_left
  intro hit
  have ne : first M H N ≠ 3 - d := t.singleSign k s o.hi u o.lo c.mixed.lo o.forward
  have eq : first M H N = 3 - (3 - d) := by unfold Red at s hit; omega
  exact u ⟨_,c.mixed.lo,hit,t.mismatch k (rr s) o.hi c eq⟩

/-- An unpaired source can send and receive only the sign of its outgoing hit. -/
theorem PartnerTests.incident (t : PartnerTests M) (k : Blue b) (s : Red d)
    (o : OneWay M H L b d) (u : ¬ HasPartner M b H) :
    IncidentSign M b H d := by
  intro A a
  constructor
  · intro r
    have ne : first M H A ≠ 3 - d := t.singleSign k s o.hi u o.lo a o.forward
    unfold Red at r s
    omega
  intro r
  by_contra bad
  have e : first M A H = 3 - d := by unfold Red at r s; omega
  have m := (a.colour H).resolve_left fun v ↦ u ⟨A,a,v,r⟩
  exact u (t.opposite k s ⟨a,by rw [bd k]; exact o.hi,e,m⟩ o)

/-- The two-step tests supply partners on the outside of the path
A,H,L,P. Both middle vertices are assumed unpaired for contradiction. -/
theorem PartnerTests.path (t : PartnerTests M) (sep : ReciprocalSeparation M)
    (k : Blue b) (s : Red d) (o : OneWay M H L b d) (u : ¬ HasPartner M b H) :
    HasPartner M (7 - b) L := by
  by_contra v
  obtain ⟨N,V,c⟩ := conditional (M := M) H k (rr s)
  have miss := t.missed k s o u c
  obtain ⟨A,a,r⟩ := t.incoming k s o v c miss
  have hi := t.incident k s o u
  have left : OneWay M A H (7 - b) d :=
    ⟨a,by rw [bd k]; exact o.hi,(hi A a).2 r,
      (a.colour H).resolve_left fun q ↦ u ⟨A,a,q,r⟩⟩
  obtain ⟨K,g,ak,ka⟩ := t.same k s left o v
  obtain ⟨S,j⟩ := sep k g a (ka.symm ▸ s) (ak.symm ▸ rr s)
  obtain ⟨P,p,w⟩ := t.outgoing (br k) o.lo
  have y : OneWay M L P (7 - b) (first M L P) :=
    ⟨o.lo,p,rfl,(o.lo.colour P).resolve_left fun z ↦ v ⟨P,p,w,z⟩⟩
  have sign := (t.incident (br k) w y v H (by rw [bd k]; exact o.hi)).2
    (show Red (first M H L) from o.forward.symm ▸ s)
  have lp : first M L P = d := sign.symm.trans o.forward
  have lo : IncidentSign M (7 - b) L d := lp ▸ t.incident (br k) w y v
  have right : OneWay M L P (7 - b) d := lp ▸ y
  rw [bd k] at p
  have paired : HasPartner M b P := by
    by_contra z
    obtain ⟨D,f,hd,dh⟩ := t.same (br k) s (A := H) (by rw [bd k]; exact o)
      right (by rwa [bd k])
    exact u ⟨D,f,hd.symm ▸ rr s,dh.symm ▸ s⟩
  obtain ⟨Q,q,m,n⟩ := paired
  obtain ⟨T,i⟩ := sep k p q m n
  exact t.unpairedPath k s left o right u v hi lo c miss j i ak ka

end RACatalog.S0N2.RA79.PairSamples
