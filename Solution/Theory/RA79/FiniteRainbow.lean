/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FiniteReturn
public import Solution.Theory.RA79.FiniteAll
public import Solution.Theory.RA79.FiniteThree
public import Solution.Theory.RA79.FiniteFour
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-! # Rainbow returns after arbitrary finite deletions in 79₈₃ -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Cslib.RelationAlgebra
variable {X : Type*} {M : code.Rep X} {E : Finset X} {k : X → Fin 3}

namespace OffFinite

theorem noCuts (p : OffFinite M E k) (cuts : Cuts M E k) : False := by
  obtain ⟨c,s⟩ := Cut.stableExists p cuts
  have bad (u) (h : RA79.Cut.shapes (c.profile u) (c.profile (!u))) : False := by
    obtain ⟨i,r,j,ir,ij,rj,d⟩ := h
    rcases d with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · exact c.notAll p cuts s u a b
    · exact c.notThree p s ij ir rj.symm b (by simpa using a)
    apply c.notFour p s ij ir rj.symm
    intro v
    rcases (show v = u ∨ v = !u by cases u <;> cases v <;> decide) with h | h
    · exact h.symm ▸ a
    · exact h.symm ▸ b
  exact (c.classification p cuts).elim (bad false) (bad true)

theorem notTwo [Nonempty X] (p : OffFinite M E k) : ¬ Two M E k := by
  intro two
  obtain ⟨_,_,q,cuts⟩ := p.cutsOfTwo two
  exact q.noCuts cuts

/-- In a three-colouring off E, rainbow returns occur beyond every finite test. -/
theorem rainbow [Nonempty X] (p : OffFinite M E k) (F : Finset X) :
    ∃ l h w, Return M F l h w ∧ l ∉ E ∧ h ∉ E ∧ w ∉ E ∧
      k l ≠ k h ∧ k w ≠ k h ∧ k w ≠ k l := by
  classical
  by_contra! no
  apply p.notTwo
  refine ⟨F ∪ E,Finset.subset_union_right,fun l h w r ↦ ?_⟩
  obtain ⟨ol,oh,ow⟩ := return_ne Finset.subset_union_right r
  have q : Return M F l h w := ⟨r.edge,r.up,r.down,
    fun _ f ↦ r.low _ (Finset.mem_union_left _ f),
    fun _ f ↦ r.high _ (Finset.mem_union_left _ f)⟩
  exact or_iff_not_imp_left.mpr (no l h w q ol oh ow (p ol oh r.edge))

end OffFinite

/-- A finite test for a rainbow return. Only edges of the sample outside
the deletion set are required to be properly coloured. -/
def RainbowTest (M : code.Rep X) (F G E : Finset X) :=
  ∀ k : X → Fin 3, (∀ x ∈ G, ∀ y ∈ G, x ∉ E → y ∉ E → Red (M.L x y) → k x ≠ k y) →
    ∃ l ∈ G, ∃ h ∈ G, ∃ w ∈ G, Return M F l h w ∧ l ∉ E ∧ h ∉ E ∧ w ∉ E ∧
      k l ≠ k h ∧ k w ≠ k h ∧ k w ≠ k l

variable (M) [Nonempty X]

private theorem rainbowTestExists (F E : Finset X) : ∃ G, RainbowTest M F G E := by
  classical
  unfold RainbowTest
  by_contra! no
  choose col good bad using no
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  have mem (x : X) : ∀ᶠ G in f, x ∈ G :=
    ((eventually_ge_atTop ({x} : Finset X)).filter_mono (Ultrafilter.of_le _)).mono
      fun _ sub ↦ sub (Finset.mem_singleton_self x)
  have pick (x : X) : ∃ i, ∀ᶠ G in f, col G x = i :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun G ↦ ⟨_,rfl⟩)
  choose k eq using pick
  have val (x) := (mem x).and (eq x)
  have p : OffFinite M E k := by
    intro x y ox oy r e
    obtain ⟨G,⟨hx,a⟩,hy,b⟩ := ((val x).and (val y)).exists
    exact good G x hx y hy ox oy r (a.trans (e.trans b.symm))
  obtain ⟨l,h,w,r,ol,oh,ow,lh,wh,wl⟩ := p.rainbow F
  obtain ⟨G,⟨ml,a⟩,⟨mh,b⟩,mw,c⟩ := ((val l).and ((val h).and (val w))).exists
  have := bad G l ml h mh w mw r ol oh ow
  rw [a,b,c] at this
  exact wl (this lh wh)

omit [Nonempty X] in
private theorem RainbowTest.extend {M : code.Rep X} {F G H E D : Finset X}
    (t : RainbowTest M F G E) (sub : G ⊆ H) (agree : ∀ x ∈ G, x ∈ E ↔ x ∈ D) :
    RainbowTest M F H D := by
  intro k p
  obtain ⟨l,a,h,b,w,c,r,ol,oh,ow,d⟩ := t k fun x m y n ox oy ↦
    p x (sub m) y (sub n) (mt (agree x m).mpr ox) (mt (agree y n).mpr oy)
  exact ⟨l,sub a,h,sub b,w,sub c,r,mt (agree l a).mpr ol,
    mt (agree h b).mpr oh,mt (agree w c).mpr ow,d⟩

/-- First test the fixed deletion. Any additional deletion which spoils
that test must hit the finite sample, so only finitely many branches arise. -/
private theorem rainbowTestMore (F : Finset X) (n : ℕ) :
    ∀ E : Finset X, ∃ G, ∀ D : Finset X, E ⊆ D → D.card ≤ E.card + n → RainbowTest M F G D := by
  classical
  induction n with
  | zero =>
    intro E
    obtain ⟨G,t⟩ := rainbowTestExists M F E
    exact ⟨G,fun D sub h ↦ Finset.eq_of_subset_of_card_le sub h ▸ t⟩
  | succ n ih =>
    intro E
    obtain ⟨G,t⟩ := rainbowTestExists M F E
    choose H u using ih
    refine ⟨G ∪ G.biUnion (fun x ↦ H (insert x E)),fun D sub size ↦ ?_⟩
    by_cases same : ∀ x ∈ G, x ∈ E ↔ x ∈ D
    · exact t.extend Finset.subset_union_left same
    push Not at same
    obtain ⟨x,m,diff⟩ := same
    obtain ⟨xe,xd⟩ := diff.resolve_left fun a ↦ a.2 (sub a.1)
    have h := u (insert x E) D (Finset.insert_subset xd sub)
      (by rw [Finset.card_insert_of_notMem xe]; omega)
    exact h.extend (fun _ z ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,m,z⟩))
      (fun _ _ ↦ Iff.rfl)

/-- One finite sample suffices for all deletions of at most n vertices. -/
theorem finiteRainbow (F : Finset X) (n : ℕ) :
    ∃ G, F ⊆ G ∧ ∀ E : Finset X, E.card ≤ n → RainbowTest M F G E := by
  classical
  obtain ⟨G,t⟩ := rainbowTestMore M F n ∅
  exact ⟨F ∪ G,Finset.subset_union_left,fun E h ↦
    (t E (Finset.empty_subset _) (by simpa)).extend Finset.subset_union_right (fun _ _ ↦ Iff.rfl)⟩

omit [Nonempty X] in
theorem catalogFiniteRainbow {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X)
    (F : Finset X) (n : ℕ) :
    ∃ G, F ⊆ G ∧ ∀ E : Finset X, E.card ≤ n → RainbowTest (sound.repOfNetwork sat) F G E := by
  have : Nonempty X := ⟨root⟩
  exact finiteRainbow _ F n

end RACatalog.S0N2.RA79
