/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossOverlap
public import Solution.Theory.RA79.SampleWitness

/-!
# Rules for finite arrays of samples

A return only needs three pairwise couplings. The signed companion
implication uses the additional information in `Mixed.below`. In particular
we do not impose it on a pair with only a joint comparison.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d e : ℕ} {H L W P Q : Ultrafilter X}

theorem Joint.revRed (j : Joint M P Q d) (r : Red d) : Joint M Q P (3 - d) := by
  have h := j.reverse
  rwa [show code.conv d = 3 - d by rcases r with rfl|rfl <;> rfl] at h

theorem Joint.revBlue (j : Joint M P Q b) (k : Blue b) : Joint M Q P (7 - b) := by
  have h := j.reverse
  rwa [show code.conv b = 7 - b by rcases k with rfl|rfl <;> rfl] at h

theorem orderedJoint (e : first M P Q = d) : Joint M P Q d :=
  e ▸ separate M P Q

structure Arch (M : code.Rep X) (H L W : Ultrafilter X) (b d : ℕ) : Prop where
  hi : AtEnd M b H
  lo : AtEnd M (7 - b) L
  hl : Joint M H L d
  hw : Joint M H W b
  wl : Joint M W L b

theorem Joint.arch (j : Joint M H L d) (k : Blue b) (r : Red d)
    (p : AtEnd M b H) (q : AtEnd M (7 - b) L) : ∃ W, Arch M H L W b d := by
  have h : code.cyc b (code.conv (7 - b)) d = true := by
    rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide
  obtain ⟨W,u,v⟩ := j.witness (a := b) (b := 7 - b)
    (by change b < 5; unfold Blue at k; omega)
    (by change 7 - b < 5; unfold Blue at k; omega) h
  have e := v.revBlue (br k)
  rw [bd k] at e
  exact ⟨W,p,q,j,u,e⟩

theorem Mixed.arch (m : Mixed M H L W b d) (p : AtEnd M b H) :
    Arch M H L W b d := ⟨p,m.lo,m.hl,m.hw,m.wl⟩

theorem Mixed.backArch (m : Mixed M L H W (7 - b) d) (k : Blue b) (r : Red d)
    (p : AtEnd M (7 - b) L) : Arch M H L W b (3 - d) := by
  have h := m.lo
  have u := m.wl.revBlue (br k)
  have v := m.hw.revBlue (br k)
  rw [bd k] at h u v
  exact ⟨h,p,m.hl.revRed r,u,v⟩

structure Window (M : code.Rep X) (W : Ultrafilter X) (b : ℕ) : Prop where
  above : ∃ p, ∀ᶠ w in W, M.L w p = b
  below : ∃ p, ∀ᶠ w in W, M.L w p = 7 - b

theorem Arch.window (a : Arch M H L W b d) (k : Blue b) : Window M W b :=
  ⟨upperBound k a.lo a.wl,upperBound (br k) (by rw [bd k]; exact a.hi) (a.hw.revBlue k)⟩

theorem Window.flip (a : Window M W b) (k : Blue b) : Window M W (7 - b) :=
  ⟨a.below,by rw [bd k]; exact a.above⟩

theorem Arch.free (a : Arch M H L W b d) (k : Blue b) : Escapes W := by
  obtain ⟨D,v,rfl,g⟩ := a.hw
  subst H
  intro x
  apply (g.and (pull (a.hi {x}))).mono
  rintro y ⟨e,h⟩ eq
  rw [← eq] at e
  have c := h x (Finset.mem_singleton_self _)
  rw [flip M k e] at c
  unfold Red at c
  unfold Blue at k
  omega

theorem Arch.cover (a : Arch M H L W b d) (k : Blue b) : CoversRows M H L W := by
  intro R
  have r := rangeFirst (a.free k) M R
  by_cases h : first M R W = b
  · refine .inr (.inl ((a.lo.colour R).resolve_right ?_))
    intro e
    have t := a.wl.before R
    rw [h,e] at t
    rcases k with rfl|rfl <;> contradiction
  by_cases l : first M R W = 7 - b
  · refine .inl ((a.hi.colour R).resolve_right ?_)
    intro e
    have t := a.hw.before R
    rw [e,l] at t
    rcases k with rfl|rfl <;> contradiction
  right; right
  unfold Red
  unfold Blue at k
  omega

theorem Window.mark (a : Window M W b) (k : Blue b) (r : Red d)
    (q : AtEnd M b Q) (p : first M P W = d) (u : first M P Q = d) :
    first M Q W = 7 - b :=
  aboveFirst k a.above q (p.symm ▸ r) (p.trans u.symm)

theorem Window.child (a : Window M W b) (m : Mixed M P Q H b d)
    (p : first M P W = d) : first M Q W = b := m.below W a.below p

end RACatalog.S0N2.RA79.PairSamples
