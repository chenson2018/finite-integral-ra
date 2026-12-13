/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FourMany
public import Solution.Theory.RA79.JointDomain
public import Solution.Theory.RA79.FourLimit

/-! # Normalized tests for simultaneous roots -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {x y m : Probe M} {b : ℕ}

namespace MissedTable
variable (t : MissedTable x y m b)

noncomputable def tripleAvg (s r : Finset X → Finset X → Finset X → X) : Fin 5 :=
  avg fun i ↦ avg fun j ↦ avg fun k ↦ t.col (s i j k) (r i j k)

private theorem avgTest {P : Fin 5 → Prop} {f : Finset X → Fin 5}
    (h : P (avg f)) : ∀ᶠ i in U X, P (f i) :=
  (avg_eventually f).mono fun _ e ↦ (congrArg P e).mpr h

private theorem distinct3 {s r : Finset X → Finset X → Finset X → X}
    (h : t.tripleAvg s r ≠ 0) :
    ∀ᶠ i in U X, ∀ᶠ j in U X, ∀ᶠ k in U X, s i j k ≠ r i j k := by
  unfold tripleAvg at h
  refine (avgTest (P := (· ≠ 0)) h).mono fun _ e ↦
    (avgTest (P := (· ≠ 0)) e).mono fun _ f ↦
      (avgTest (P := (· ≠ 0)) f).mono fun _ g eq ↦ g ?_
  unfold col orient
  rw [(M.eq_zero_iff _ _).mpr eq,ite_eq_left rfl]

private theorem quadTest {P : Fin 5 → Prop} {s r : Finset X → Finset X → Finset X → Finset X → X}
    (h : P (t.quad s r)) :
    ∀ᶠ i in U X, ∀ᶠ j in U X, ∀ᶠ k in U X, ∀ᶠ l in U X, P (t.col (s i j k l) (r i j k l)) := by
  unfold quad at h
  exact (avgTest h).mono fun _ e ↦
    (avgTest e).mono fun _ f ↦ (avgTest f).mono fun _ ↦ avgTest

private theorem quadRed {s r : Finset X → Finset X → Finset X → Finset X → X}
    (h : Red (t.quad s r).val) :
    ∀ᶠ i in U X, ∀ᶠ j in U X, ∀ᶠ k in U X, ∀ᶠ l in U X, Red (M.L (s i j k l) (r i j k l)) :=
  (t.quadTest (P := fun a ↦ Red a.val) h).mono fun _ e ↦
    e.mono fun _ f ↦ f.mono fun _ g ↦ g.mono fun _ ↦ (t.red _ _).mp

private theorem quadBlue {s r : Finset X → Finset X → Finset X → Finset X → X}
    (h : Blue (t.quad s r).val) :
    ∀ᶠ i in U X, ∀ᶠ j in U X, ∀ᶠ k in U X, ∀ᶠ l in U X, ¬ Red (M.L (s i j k l) (r i j k l)) :=
  (t.quadTest (P := fun a ↦ Blue a.val) h).mono fun _ e ↦
    e.mono fun _ f ↦ f.mono fun _ g ↦ g.mono fun _ u n ↦ rb ((t.red _ _).mpr n) u rfl

theorem many01 (nr : ¬ ManyRootExtension M) (s r z : Finset X → Finset X → X) :
    noMany5 (t.quad (fun i _ _ l ↦ s i l) (fun _ j _ l ↦ r j l))
      (t.quad (fun _ j _ l ↦ s j l) (fun i _ _ l ↦ r i l))
      (t.quad (fun _ _ k l ↦ z k l) (fun i _ _ l ↦ s i l))
      (t.quad (fun _ _ k l ↦ z k l) (fun i _ _ l ↦ r i l))
      (t.tripleAvg (fun i _ k ↦ z i k) (fun _ j k ↦ z j k)) :=
  fun a e c d ↦ Classical.byContradiction fun h ↦
    fourMany01 nr (U X) s r z (t.quadRed a) (t.quadBlue e) (t.quadRed c) (t.quadRed d)
      (t.distinct3 h)

theorem many02 (nr : ¬ ManyRootExtension M) (s r z : Finset X → Finset X → X) :
    noMany5 (t.quad (fun i _ k _ ↦ s i k) (fun _ j k _ ↦ r j k))
      (t.quad (fun _ j k _ ↦ s j k) (fun i _ k _ ↦ r i k))
      (t.quad (fun _ _ k l ↦ z k l) (fun i _ k _ ↦ s i k))
      (t.quad (fun _ _ k l ↦ z k l) (fun i _ k _ ↦ r i k))
      (t.tripleAvg (fun i j _ ↦ z i j) (fun i _ k ↦ z i k)) :=
  fun a e c d ↦ Classical.byContradiction fun h ↦
    fourMany02 nr (U X) s r z (t.quadRed a) (t.quadBlue e) (t.quadRed c) (t.quadRed d)
      (t.distinct3 h)

theorem many10 (nr : ¬ ManyRootExtension M) (s r z : Finset X → Finset X → X) :
    noMany5 (t.quad (fun _ j _ l ↦ s j l) (fun _ _ k l ↦ r k l))
      (t.quad (fun _ _ k l ↦ s k l) (fun _ j _ l ↦ r j l))
      (t.quad (fun i _ _ l ↦ z i l) (fun _ j _ l ↦ s j l))
      (t.quad (fun i _ _ l ↦ z i l) (fun _ j _ l ↦ r j l))
      (t.tripleAvg (fun i _ k ↦ z i k) (fun _ j k ↦ z j k)) :=
  fun a e c d ↦ Classical.byContradiction fun h ↦
    fourMany10 nr (U X) s r z (t.quadRed a) (t.quadBlue e) (t.quadRed c) (t.quadRed d)
      (t.distinct3 h)

theorem many12 (nr : ¬ ManyRootExtension M) (s r z : Finset X → Finset X → X) :
    noMany5 (t.quad (fun i j _ _ ↦ s i j) (fun i _ k _ ↦ r i k))
      (t.quad (fun i _ k _ ↦ s i k) (fun i j _ _ ↦ r i j))
      (t.quad (fun i _ _ l ↦ z i l) (fun i j _ _ ↦ s i j))
      (t.quad (fun i _ _ l ↦ z i l) (fun i j _ _ ↦ r i j))
      (t.tripleAvg (fun i j _ ↦ z i j) (fun i _ k ↦ z i k)) :=
  fun a e c d ↦ Classical.byContradiction fun h ↦
    fourMany12 nr (U X) s r z (t.quadRed a) (t.quadBlue e) (t.quadRed c) (t.quadRed d)
      (t.distinct3 h)

theorem many20 (nr : ¬ ManyRootExtension M) (s r z : Finset X → Finset X → X) :
    noMany5 (t.quad (fun _ j k _ ↦ s j k) (fun _ j _ l ↦ r j l))
      (t.quad (fun _ j _ l ↦ s j l) (fun _ j k _ ↦ r j k))
      (t.quad (fun i j _ _ ↦ z i j) (fun _ j k _ ↦ s j k))
      (t.quad (fun i j _ _ ↦ z i j) (fun _ j k _ ↦ r j k))
      (t.tripleAvg (fun i _ k ↦ z i k) (fun _ j k ↦ z j k)) :=
  fun a e c d ↦ Classical.byContradiction fun h ↦
    fourMany20 nr (U X) s r z (t.quadRed a) (t.quadBlue e) (t.quadRed c) (t.quadRed d)
      (t.distinct3 h)

theorem many21 (nr : ¬ ManyRootExtension M) (s r z : Finset X → Finset X → X) :
    noMany5 (t.quad (fun i _ k _ ↦ s i k) (fun i _ _ l ↦ r i l))
      (t.quad (fun i _ _ l ↦ s i l) (fun i _ k _ ↦ r i k))
      (t.quad (fun i j _ _ ↦ z i j) (fun i _ k _ ↦ s i k))
      (t.quad (fun i j _ _ ↦ z i j) (fun i _ k _ ↦ r i k))
      (t.tripleAvg (fun i j _ ↦ z i j) (fun i _ k ↦ z i k)) :=
  fun a e c d ↦ Classical.byContradiction fun h ↦
    fourMany21 nr (U X) s r z (t.quadRed a) (t.quadBlue e) (t.quadRed c) (t.quadRed d)
      (t.distinct3 h)

end MissedTable
end RACatalog.S0N2.RA79.PageCover.Probe
