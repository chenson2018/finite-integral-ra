/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OrderedSamples

/-! # Contacts between extreme samples and middle samples -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe
open Filter Deletion Vertex
variable {X : Type*} {M : code.Rep X} {s t : Probe M} {A B C : Vertex M} {k : ℕ}
  {P : X → Prop}

/-- The support and the blue comparison at the specified end. -/
def Extreme (s : Probe M) (A : Vertex M) (k : ℕ) :=
  ∀ F : Finset X, ∀ᶠ i in U X, s.val i ∉ F ∧
    ∀ x ∈ F, (A.val x ↔ Red (M.L x (s.val i))) ∧ (Red (M.L x (s.val i)) ∨ M.L x (s.val i) = k)

def Middle (s : Probe M) (A B C : Vertex M) (k : ℕ) :=
  ∀ F, ∀ᶠ i in U X, Marker A B C k F (s.val i)

namespace Extreme
variable (e : s.Extreme A k)
include e

theorem fresh : s.Fresh :=
  fun x ↦ (e {x}).mono fun _ u eq ↦ u.1 (Finset.mem_singleton.mpr eq)

theorem tests : s.Tests A.val :=
  fun x ↦ (e {x}).mono fun _ u ↦ (u.2 x (Finset.mem_singleton_self x)).1

theorem endAt : A.EndAt k := by
  intro F
  obtain ⟨_,u⟩ := (e F).exists
  exact ⟨_,u⟩

theorem realize (h : ∀ᶠ i in U X, P (s.val i)) : EndFrom M A.val P k := by
  intro F
  obtain ⟨i,⟨o,f⟩,p⟩ := ((e F).and h).exists
  exact ⟨_,o,p,fun x u ↦ (f x u).1,fun x u ↦ (f x u).2⟩

theorem force (h : EndForces M A.val P k) : ∀ᶠ i in U X, P (s.val i) := by
  obtain ⟨F,f⟩ := h
  exact (e F).mono fun _ u ↦ f _ u.1 u.2

theorem hit (f : t.Tests P) (h : EndForces M A.val P k) : Red (s.L t) :=
  f.hit.mpr (e.force h)

theorem fromHit (f : t.Tests P) (h : Red (s.L t)) : EndFrom M A.val P k :=
  e.realize (f.hit.mp h)

end Extreme

namespace Middle
variable (m : s.Middle A B C k)
include m

theorem fresh : s.Fresh :=
  fun x ↦ (m {x}).mono fun _ u eq ↦ u.out (Finset.mem_singleton.mpr eq)

theorem tests : s.Tests C.val :=
  fun x ↦ (m {x}).mono fun _ u ↦ u.exactOn x (Finset.mem_singleton_self x)

theorem samples (h : ∀ᶠ i in U X, P (s.val i)) :
    Samples M C.val P (Marker A B C k) := by
  intro F
  obtain ⟨i,t,p⟩ := ((m F).and h).exists
  exact ⟨_,t.out,p,t.exactOn,t⟩

theorem diag : s.L s = k := by
  obtain ⟨i,h,f⟩ := ((m ∅).and (labels s s)).exists
  obtain ⟨_,e,u⟩ := (f.and (m {s.val i})).exists
  exact e.symm.trans (u.up _ (Finset.mem_singleton_self _) h.leaf h.self)

end Middle

def Reflecting (s : Probe M) (k : ℕ) :=
  ∃ A, s.Extreme A k ∧ Blue k ∧ ReflectsAt M A.val k

def Marked (s : Probe M) (k : ℕ) :=
  ∃ A B C, s.Middle A B C k ∧ LocalCentre A B C k

theorem reflect (a : s.Reflecting k) (v : t.Fresh) (h : Red (s.L t)) : Red (t.L s) := by
  obtain ⟨A,e,_,back⟩ := a
  exact e.tests.hit.mpr (t.tests.force v (back (e.fromHit t.tests h)))

theorem contact (nr : ¬ ManyRootExtension M)
    (a : s.Marked k) (b : t.Reflecting k) (h : Red (s.L t)) : Red (t.L s) := by
  obtain ⟨A,B,C,m,p⟩ := a
  obtain ⟨H,e,u,back⟩ := b
  apply e.hit m.tests
  refine (p.markerContact nr u e.endAt back ?_).2
  rintro ⟨F,f⟩
  obtain ⟨_,w,r⟩ := ((m F).and (e.tests.hit.mp h)).exists
  exact f _ w r

theorem advance {k : ℕ} {u : Probe M} (b : Blue k)
    (a : s.L t = k) (h : t.L u = k) (f : ¬ Red (s.L u)) : s.L u = k := by
  obtain ⟨_,_,_,l,m,n⟩ := triple s t u
  exact m.symm.trans (step M b (l.trans a) (n.trans h) (by rwa [m]))

theorem Extreme.label (e : t.Extreme A k) (h : ¬ Red (s.L t)) : s.L t = k := by
  obtain ⟨i,g⟩ := (labels s t).exists
  obtain ⟨_,l,_,v⟩ := (g.and (e {s.val i})).exists
  exact l.symm.trans ((v _ (Finset.mem_singleton_self _)).2.resolve_left (by rwa [l]))

noncomputable def table (nr : ¬ ManyRootExtension M) :
    OrderedTable (Probe M) where
  L := L
  joint := Joint
  fresh := Fresh
  reflecting := Reflecting
  marked := Marked
  reflect := reflect
  contact := contact nr
  advance := advance
  cycle := cycle
  early := early
  late := late
  blue := blue
  back := backMany nr

end RACatalog.S0N2.RA79.PageCover.Probe
