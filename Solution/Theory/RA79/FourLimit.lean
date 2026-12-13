/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FourRoot
public import Solution.Theory.RA79.MissedPalette

/-! # Normalized labels on four ordered samples -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {x y m : Probe M} {b : ℕ}

theorem existsAvg (f : Finset X → Fin 5) : ∃ d, ∀ᶠ i in U X, f i = d :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun _ ↦ ⟨_,rfl⟩)

noncomputable def avg (f : Finset X → Fin 5) : Fin 5 := (existsAvg f).choose

theorem avg_eventually (f : Finset X → Fin 5) : ∀ᶠ i in U X, f i = avg f :=
  (existsAvg f).choose_spec

theorem avg_eq {f : Finset X → Fin 5} {d : Fin 5} (h : ∀ᶠ i in U X, f i = d) :
    avg f = d := by
  obtain ⟨_,p,q⟩ := ((avg_eventually f).and h).exists
  exact p.symm.trans q

theorem avg_const (d : Fin 5) : avg (X := X) (fun _ ↦ d) = d :=
  avg_eq (Eventually.of_forall fun _ ↦ rfl)

theorem avg_inv (f : Finset X → Fin 5) : avg (fun i ↦ inv5 (f i)) = inv5 (avg f) :=
  avg_eq ((avg_eventually f).mono fun _ e ↦ congrArg inv5 e)

private theorem avg_tri {f g h : Finset X → Fin 5}
    (a : ∀ i, tri5 (f i) (g i) (h i) = true) : tri5 (avg f) (avg g) (avg h) = true := by
  obtain ⟨i,p,q,r⟩ := ((avg_eventually f).and ((avg_eventually g).and (avg_eventually h))).exists
  rw [← p,← q,← r]
  exact a i

private theorem avg_test {P : ℕ → Prop} {f : Finset X → Fin 5}
    (h : P (avg f).val) : ∀ᶠ i in U X, P (f i).val :=
  (avg_eventually f).mono fun _ e ↦ (congrArg (fun n : Fin 5 ↦ P n.val) e).mpr h

namespace MissedTable
variable (t : MissedTable x y m b)

noncomputable def quad (s r : Finset X → Finset X → Finset X → Finset X → X) : Fin 5 :=
  avg fun i ↦ avg fun j ↦ avg fun k ↦ avg fun l ↦ t.col (s i j k l) (r i j k l)

theorem tri4 (s r p : Finset X → Finset X → Finset X → Finset X → X) :
    tri5 (t.quad s r) (t.quad r p) (t.quad s p) = true :=
  avg_tri fun _ ↦ avg_tri fun _ ↦ avg_tri fun _ ↦ avg_tri fun _ ↦ t.tri _ _ _

private theorem red4 {s r : Finset X → Finset X → Finset X → Finset X → X}
    (a : Red (t.quad s r).val) :
    ∀ᶠ i in U X, ∀ᶠ j in U X, ∀ᶠ k in U X, ∀ᶠ l in U X, Red (M.L (s i j k l) (r i j k l)) := by
  unfold quad at a
  exact (avg_test a).mono fun _ e ↦
    (avg_test e).mono fun _ f ↦ (avg_test f).mono fun _ g ↦
      (avg_test g).mono fun _ h ↦ (t.red _ _).mp h

private theorem blue4 {s r : Finset X → Finset X → Finset X → Finset X → X}
    (a : Blue (t.quad s r).val) :
    ∀ᶠ i in U X, ∀ᶠ j in U X, ∀ᶠ k in U X, ∀ᶠ l in U X, ¬ Red (M.L (s i j k l) (r i j k l)) := by
  unfold quad at a
  exact (avg_test a).mono fun _ e ↦
    (avg_test e).mono fun _ f ↦ (avg_test f).mono fun _ g ↦
      (avg_test g).mono fun _ h n ↦ rb ((t.red _ _).mpr n) h rfl

theorem root0 (nr : ¬ RootInExtension M) (s r : Finset X → Finset X → Finset X → X)
    (p : Finset X → Finset X → X) :
    noRoot5 (t.quad (fun i _ k l ↦ s i k l) (fun _ j k l ↦ r j k l))
      (t.quad (fun _ j k l ↦ s j k l) (fun i _ k l ↦ r i k l))
      (t.quad (fun _ _ k l ↦ p k l) (fun i _ k l ↦ s i k l))
      (t.quad (fun _ _ k l ↦ p k l) (fun i _ k l ↦ r i k l)) :=
  fun a e c d ↦ fourRoot0 nr (U X) s r p (t.red4 a) (t.blue4 e) (t.red4 c) (t.red4 d)

theorem root1 (nr : ¬ RootInExtension M) (s r : Finset X → Finset X → Finset X → X)
    (p : Finset X → Finset X → X) :
    noRoot5 (t.quad (fun i j _ l ↦ s i j l) (fun i _ k l ↦ r i k l))
      (t.quad (fun i _ k l ↦ s i k l) (fun i j _ l ↦ r i j l))
      (t.quad (fun i _ _ l ↦ p i l) (fun i j _ l ↦ s i j l))
      (t.quad (fun i _ _ l ↦ p i l) (fun i j _ l ↦ r i j l)) :=
  fun a e c d ↦ fourRoot1 nr (U X) s r p (t.red4 a) (t.blue4 e) (t.red4 c) (t.red4 d)

theorem root2 (nr : ¬ RootInExtension M) (s r : Finset X → Finset X → Finset X → X)
    (p : Finset X → Finset X → X) :
    noRoot5 (t.quad (fun i j k _ ↦ s i j k) (fun i j _ l ↦ r i j l))
      (t.quad (fun i j _ l ↦ s i j l) (fun i j k _ ↦ r i j k))
      (t.quad (fun i j _ _ ↦ p i j) (fun i j k _ ↦ s i j k))
      (t.quad (fun i j _ _ ↦ p i j) (fun i j k _ ↦ r i j k)) :=
  fun a e c d ↦ fourRoot2 nr (U X) s r p (t.red4 a) (t.blue4 e) (t.red4 c) (t.red4 d)

end MissedTable
end RACatalog.S0N2.RA79.PageCover.Probe
