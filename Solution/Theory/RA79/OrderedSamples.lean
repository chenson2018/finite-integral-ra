/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OrderedTable
public import Solution.Theory.RA79.LocalMarkers

/-! # Iterated labels of finite-test samples -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Filter Deletion Vertex
variable {X : Type*} {M : code.Rep X}

/-- A choice of a point for each finite set of tests. We also allow
auxiliary points, such as the middle of a red path, which need not
escape finite sets. -/
structure Probe (M : code.Rep X) where
  val : Finset X → X

namespace Probe
noncomputable section
variable {s t u : Probe M} {P Q : X → Prop} {b d : ℕ}

def U (X : Type*) := Ultrafilter.of (atTop : Filter (Finset X))

theorem large (F : Finset X) : ∀ᶠ i in U X, F ⊆ i :=
  (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)

def Fresh (s : Probe M) := ∀ x, ∀ᶠ i in U X, s.val i ≠ x

def Tests (s : Probe M) (P : X → Prop) :=
  ∀ x, ∀ᶠ i in U X, P x ↔ Red (M.L x (s.val i))

def support (s : Probe M) (x : X) := ∀ᶠ i in U X, Red (M.L x (s.val i))

theorem neg {p : Finset X → Prop} (h : ¬ ∀ᶠ i in U X, p i) :
    ∀ᶠ i in U X, ¬ p i := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp h)

theorem tests (s : Probe M) : s.Tests s.support := by
  intro x
  by_cases h : s.support x
  · exact (show ∀ᶠ i in U X, Red (M.L x (s.val i)) from h).mono fun _ r ↦ iff_of_true h r
  exact (neg h).mono fun _ r ↦ iff_of_false h r

theorem Fresh.escapes (h : s.Fresh) (F : Finset X) : ∀ᶠ i in U X, s.val i ∉ F :=
  ((eventually_all_finset F).mpr (fun x _ ↦ h x)).mono fun _ m w ↦ m _ w rfl

theorem Tests.sample (v : s.Tests P) (h : s.Fresh) (F : Finset X) :
    ∀ᶠ i in U X, s.val i ∉ F ∧ ∀ x ∈ F, P x ↔ Red (M.L x (s.val i)) :=
  (h.escapes F).and ((eventually_all_finset F).mpr fun x _ ↦ v x)

theorem Tests.realize (v : s.Tests P) (h : s.Fresh) (a : ∀ᶠ i in U X, Q (s.val i)) :
    From M P Q := by
  intro F
  obtain ⟨i,⟨o,t⟩,m⟩ := ((v.sample h F).and a).exists
  exact ⟨_,o,m,t⟩

theorem Tests.force (v : s.Tests P) (h : s.Fresh) (a : Forces M P Q) :
    ∀ᶠ i in U X, Q (s.val i) := by
  obtain ⟨F,f⟩ := a
  exact (v.sample h F).mono fun _ m ↦ f _ m.1 m.2

def Joint (s t : Probe M) (d : ℕ) := ∀ᶠ i in U X, M.L (s.val i) (t.val i) = d

theorem existsLabel (s t : Probe M) :
    ∃ d : Fin 5, ∀ᶠ i in U X, ∀ᶠ j in U X, M.L (s.val i) (t.val j) = d.val := by
  apply Ultrafilter.eventually_exists_iff.mp
  exact Eventually.of_forall fun i ↦ Ultrafilter.eventually_exists_iff.mp
    (Eventually.of_forall fun j ↦ ⟨⟨_,M.lt _ _⟩,rfl⟩)

def L (s t : Probe M) := (existsLabel s t).choose.val

theorem labels (s t : Probe M) : ∀ᶠ i in U X, ∀ᶠ j in U X, M.L (s.val i) (t.val j) = s.L t :=
  (existsLabel s t).choose_spec

theorem Tests.observes (v : t.Tests P) (s : Probe M) :
    ∀ᶠ i in U X, P (s.val i) ↔ Red (s.L t) := by
  apply (labels s t).mono
  intro i h
  obtain ⟨j,e,r⟩ := (h.and (v (s.val i))).exists
  rwa [← e]

theorem Tests.hit (v : t.Tests P) : Red (s.L t) ↔ ∀ᶠ i in U X, P (s.val i) :=
  ⟨fun r ↦ (v.observes s).mono fun _ e ↦ e.mpr r,fun h ↦ by
    obtain ⟨_,e,r⟩ := ((v.observes s).and h).exists
    exact e.mp r⟩

theorem triple (s t u : Probe M) :
    ∃ x y z, M.L x y = s.L t ∧ M.L x z = s.L u ∧ M.L y z = t.L u := by
  obtain ⟨i,h,f⟩ := ((labels s t).and (labels s u)).exists
  obtain ⟨j,e,k⟩ := (h.and (labels t u)).exists
  obtain ⟨l,g,r⟩ := (f.and k).exists
  exact ⟨_,_,_,e,g,r⟩

theorem cycle (h : Red (s.L t)) (f : Red (s.L u)) (k : Red (t.L u)) :
    s.L u = 3 - s.L t ∧ t.L u = s.L t := by
  obtain ⟨x,y,z,a,b,c⟩ := triple s t u
  rw [← b,← c]
  exact cyc h a (b.symm ▸ f) (c.symm ▸ k)

theorem early (r : Red d) (h : s.Joint t d) (f : Red (s.L u)) (k : Red (t.L u)) :
    s.L u = 3 - d ∧ t.L u = d := by
  obtain ⟨_,a,b,c⟩ := (h.and ((labels s u).and (labels t u))).exists
  obtain ⟨_,m,n⟩ := (b.and c).exists
  rw [← m,← n]
  exact cyc r a (m.symm ▸ f) (n.symm ▸ k)

theorem late (r : Red d) (h : t.Joint u d) (f : Red (s.L t)) (k : Red (s.L u)) :
    s.L t = d ∧ s.L u = 3 - d := by
  obtain ⟨_,b,c⟩ := ((labels s t).and (labels s u)).exists
  obtain ⟨_,a,m,n⟩ := (h.and (b.and c)).exists
  obtain ⟨g,e⟩ := cyc f m (n.symm ▸ k) (a.symm ▸ r)
  exact ⟨e.symm.trans a,n.symm.trans (g.trans (by rw [← e,a]))⟩

theorem blue (k : Blue b) (a : s.L t = b) (h : t.L u = b) (f : s.L u = 7 - b) : False := by
  obtain ⟨_,_,_,l,m,n⟩ := triple s t u
  exact tri k (l.trans a) (n.trans h) ((flip M (br k) (m.trans f)).trans (bd k))

theorem backMany (nr : ¬ ManyRootExtension M) (f : t.Fresh) (j : u.Fresh)
    (a : Red (s.L t)) (b : Red (s.L u)) (c : Red (t.L u)) : Red (t.L s) := by
  by_contra n
  by_cases v : s.Fresh
  · have w := s.tests.realize (Q := fun x ↦ t.support x ∧ u.support x) v
      ((t.tests.hit.mp a).and (u.tests.hit.mp b))
    have z := t.tests.realize (Q := fun x ↦ ¬ s.support x ∧ u.support x) f
      ((neg (mt s.tests.hit.mpr n)).and (u.tests.hit.mp c))
    exact nr (manySuccessors w z (u.tests.realize j
      (Q := fun _ ↦ True) (Eventually.of_forall fun _ ↦ trivial)).limit)
  unfold Fresh at v
  obtain ⟨x,m⟩ := not_forall.mp v
  have e := (neg m).mono fun _ h ↦ not_not.mp h
  obtain ⟨i,xi,g⟩ := (e.and (labels s t)).exists
  obtain ⟨l,p,q⟩ := (g.and (labels t s)).exists
  obtain ⟨_,y,r⟩ := (e.and q).exists
  rw [xi] at p
  rw [y] at r
  exact n (r ▸ reverseRed M (p.symm ▸ a))

theorem back (nr : ¬ RootInExtension M) (f : t.Fresh) (j : u.Fresh)
    (a : Red (s.L t)) (b : Red (s.L u)) (c : Red (t.L u)) : Red (t.L s) :=
  backMany (fun h ↦ nr h.single) f j a b c

end
end Probe
end RACatalog.S0N2.RA79.PageCover
