/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Reciprocity
public import Solution.Theory.RA79.RiskWindow
public import Solution.Theory.RA79.Retained

/-!
# Clauses for the hidden partner tests

The first test can be applied at any other hidden path once the two
reciprocal partners have been supplied. Separation gives one separator
for the specified partner. Pairing provides a partner and separator for
the other endpoint.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H L W A B P Q : Ultrafilter X}

theorem HiddenPair.arch (t : HiddenPair M H L W b d) : Arch M H L W b d :=
  ⟨t.hi,t.lo,t.path.sides.1,t.path.sides.2.1,t.path.sides.2.2⟩

theorem Separates.arch (t : Separates M H L W b) (k : Blue b) :
    Arch M H L W b (first M H L) := by
  have wl := (orderedJoint t.right).revBlue (br k)
  rw [bd k] at wl
  exact ⟨t.hi,t.lo,separate M H L,orderedJoint t.left,wl⟩

namespace HiddenRules

theorem high (tests : PartnerTests M) (sep : ReciprocalSeparation M)
    (prev : HiddenPartners M) (k : Blue b) (r : Red d)
    (hi : AtEnd M b H) (lo : AtEnd M (7 - b) L) (path : JointPath M H L W d b)
    (a : AtEnd M (7 - b) A) (hl : first M H L = 7 - b) (lh : first M L H = b)
    (ha : first M H A ≠ 7 - b) (ah : first M A H ≠ b) :
    first M A H = d ∧ first M A W = b := by
  obtain ⟨S,s⟩ := sep k hi a ((a.colour H).resolve_right ha) ((hi.colour A).resolve_right ah)
  obtain ⟨B,T,t⟩ := tests.right sep k lo
  obtain ⟨u,_,v,_⟩ := prev k r (hiddenOfPath k r hi lo path hl lh) s t
  exact ⟨u,v⟩

theorem low (tests : PartnerTests M) (sep : ReciprocalSeparation M)
    (prev : HiddenPartners M) (k : Blue b) (r : Red d)
    (hi : AtEnd M b H) (lo : AtEnd M (7 - b) L) (path : JointPath M H L W d b)
    (a : AtEnd M b B) (lh : first M L H = b) (hl : first M H L = 7 - b)
    (lb : first M L B ≠ b) (bl : first M B L ≠ 7 - b) :
    first M B L = 3 - d ∧ first M B W = 7 - b := by
  obtain ⟨T,t⟩ := sep k a lo ((lo.colour B).resolve_right bl) ((a.colour L).resolve_right lb)
  obtain ⟨A,S,s⟩ := tests.left sep k hi
  obtain ⟨_,u,_,v⟩ := prev k r (hiddenOfPath k r hi lo path hl lh) s t
  exact ⟨u,v⟩

theorem firstOf {a b c d e f : Prop} (t : a → b → c → d → e ∧ f) :
    a → b → c → d → ¬e → False := fun p q r s n ↦ n (t p q r s).1

theorem secondOf {a b c d e f : Prop} (t : a → b → c → d → e ∧ f) :
    a → b → c → d → ¬f → False := fun p q r s n ↦ n (t p q r s).2

theorem implies {a b : Prop} (t : a → b) : a → ¬b → False := fun h n ↦ n (t h)

theorem farUp (k : Blue b) (M : code.Rep X) (P W : Ultrafilter X) :
    AtEnd M b W → first M P W = 7 - b → False := Rules.endMark k P

theorem farDown (k : Blue b) (M : code.Rep X) (P W : Ultrafilter X) :
    AtEnd M (7 - b) W → first M P W = b → False := Rules.endBack k P

theorem sameUp (k : Blue b) (r : Red d) (P : Ultrafilter X)
    (m : RiskWindow M W b) (h : AtEnd M b Q) :
    first M P W = d → first M P Q = d → first M Q W ≠ 7 - b → ¬AtEnd M b W → False :=
  fun a c n g ↦ Rules.markUp k r P (m.window g) h a c n

theorem sameDown (k : Blue b) (r : Red d) (P : Ultrafilter X)
    (m : RiskWindow M W (7 - b)) (h : AtEnd M (7 - b) Q) :
    first M P W = d → first M P Q = d → first M Q W ≠ b → ¬AtEnd M (7 - b) W → False :=
  fun a c n g ↦ n (((m.window g).mark (br k) r h a c).trans (bd k))

theorem otherUp (k : Blue b) (r : Red d) (P : Ultrafilter X)
    (m : RiskWindow M W (7 - b)) (h : AtEnd M b Q) :
    first M P W = d → first M P Q = d → first M Q W ≠ 7 - b → False :=
  fun a c n ↦ n (m.mark k r h a c fun e ↦ (Rules.neqB k e).elim)

theorem otherDown (k : Blue b) (r : Red d) (P : Ultrafilter X)
    (m : RiskWindow M W b) (h : AtEnd M (7 - b) Q) :
    first M P W = d → first M P Q = d → first M Q W ≠ b → False :=
  fun a c n ↦ n ((m.mark (br k) r h a c fun e ↦ (Rules.neqB k e.symm).elim).trans (bd k))

theorem targetDown (k : Blue b) (r : Red d) (P Q : Ultrafilter X)
    (w : Window M W b) :
    first M P W = d → first M P Q = d → first M Q W ≠ b → AtEnd M (7 - b) Q → False :=
  fun a c n q ↦ Rules.markDown k r P w q a c n

theorem redBlueWitness (j : Joint M P Q b) (k : Blue b) (r : Red d) :
    ∃ R, ∀ T, code.cyc d (first M R T) (first M P T) = true ∧
      code.cyc (7 - b) (first M R T) (first M Q T) = true := by
  apply j.witnessRowOfLegal
  all_goals rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide

theorem blueRedWitness (j : Joint M P Q b) (k : Blue b) (r : Red d) :
    ∃ R, ∀ T, code.cyc b (first M R T) (first M P T) = true ∧
      code.cyc (3 - d) (first M R T) (first M Q T) = true := by
  apply j.witnessRowOfLegal
  all_goals rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide

end HiddenRules
end RACatalog.S0N2.RA79.PairSamples
