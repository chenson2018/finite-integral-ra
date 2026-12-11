/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997.Scene
public import Solution.Theory.FarFrames
import Mathlib.Logic.Equiv.Fintype

/-!
# Sketch frames of a representation of $2997_{3013}$

A representation of $2997_{3013}$ is described around a point `x` with the tags of
`Solution.Theory.FarFrames` (the root, its five `c`-neighbours, the far points and the
`c`-neighbours of each far point that are not far points), but without the pentagons of the far
points: a `SketchFrame` only knows the atoms that every representation has between two tags
(`sketchAllowed`), where in addition the first outside neighbour of each far point is at `a` from
the root and the last one at `b`. `SketchFrame.model` turns it into a model of a board, after the
same checks as for the pentagon frames (`sketchCellsCheck` instead of `cellsCheck`).

Every representation has a sketch frame for every chart of the far points of a point (`select`
chooses the enumerations, `frame` checks the atoms).

The method is due to another agent of this project.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded2997

open Bounded Finset

/-! ### Sketch frames -/

/-- The atoms between the root and a tag. -/
def rootColor (D : Shape) : Tag → ℕ → Bool
  | .root, c => c == 0
  | .near _, c => c == 3
  | .far _, c => c == 4
  | .outside i j, c => (c == 1 || c == 2) && (j != 0 || c == 1) && (j + 1 != D.lengths i || c == 2)

/-- The atoms between two far points. -/
def betweenFar (D : Shape) (i j c : ℕ) : Bool :=
  if i = j then c == 0 else if edge D.graph i j then c == 3 else c == 1 || c == 2

/-- The atoms between the far point `i` and an outside neighbour of the far point `j`. -/
def farOutside (D : Shape) (i j c : ℕ) : Bool :=
  if i = j then c == 3 else if edge D.graph i j then c == 1 || c == 2 else c != 0

/-- The atoms between two tags in every representation of $2997_{3013}$. -/
def sketchAllowed (D : Shape) : Tag → Tag → ℕ → Bool
  | .root, u, c | u, .root, c => rootColor D u c
  | .near i, .near j, c => c == (if i = j then 0 else pent i j)
  | .far i, .far j, c => betweenFar D i j c
  | .near _, .far _, c | .far _, .near _, c => c == 1 || c == 2 || c == 4
  | .near _, .outside _ _, c | .outside _ _, .near _, c => c != 0
  | .far i, .outside j _, c | .outside j _, .far i, c => farOutside D i j c
  | .outside i k, .outside j l, c =>
      if i = j then (if k = l then c == 0 else c == 1 || c == 2) else true

/-- A naming of the points of a representation `R` by the tags of a shape. -/
structure SketchFrame {C : CycleCode} {X : Type*} (D : Shape) (R : C.Rep X) where
  /-- The point of a tag. -/
  atTag : Tag → X
  covers : ∀ x, ∃ t, D.live t = true ∧ atTag t = x
  fits : ∀ t, D.live t = true → ∀ u, D.live u = true →
    sketchAllowed D t u (R.L (atTag t) (atTag u)) = true
  stars : ∀ t, D.live t = true → (t = .root ∨ ∃ i, t = .far i) → ∀ x,
    R.L (atTag t) x = 3 → ∃ v, D.live v = true ∧ neighbor D t v = true ∧ atTag v = x
  symm : ∀ x y, R.L x y = R.L y x
  rank : C.k = 5

/-- The board allows every atom that `sketchAllowed` allows between the tags of two names. -/
def sketchCellsCheck (C : CycleCode) (D : Shape) (B : Board) (I : Index) : Bool :=
  allN B.n (fun x => D.live (I.tag.read x) && allN B.n (fun y => allN 5 (fun c =>
    !(sketchAllowed D (I.tag.read x) (I.tag.read y) c) || B.allowed C x y c)))

/-- A sketch frame gives a model of a board that passes the checks. -/
def SketchFrame.model {C : CycleCode} {X : Type*} {R : C.Rep X} {D} {B : Board}
    (A : SketchFrame D R) (I : Index) (inv : inverseCheck D B I = true)
    (fits : sketchCellsCheck C D B I = true) (stars : starCheck C D B I = true) :
    B.Model C R := by
  let use (i : ℕ) := A.atTag (I.tag.read i)
  have row {x} (hx : x < B.n) := Bool.and_eq_true_iff.mp (allN_ok fits hx)
  refine { name := use, symm := A.symm, covers := ?_, fits := ?_, complete := ?_ }
  · intro x
    obtain ⟨u, lu, e⟩ := A.covers x
    obtain ⟨lt, hit⟩ := inverse_ok inv lu
    exact ⟨I.find u, lt, by simpa [use, hit] using e⟩
  · intro x y hx hy
    have lab := A.fits _ (row hx).1 _ (row hy).1
    have lt := R.lt (use x) (use y)
    rw [A.rank] at lt
    have hit := allN_ok (allN_ok (row hx).2 hy) lt
    simpa [use, lab] using hit
  · intro x a hx ha non t e
    have h := Bool.or_eq_true_iff.mp (allN_ok (allN_ok stars hx) (A.rank ▸ ha))
    rcases h with no | yes
    · obtain ⟨k, hk, w⟩ := non
      have impossible := allN_ok no hk
      simp [w] at impossible
    · simp only [Bool.and_eq_true, beq_iff_eq] at yes
      obtain ⟨⟨rfl, cent⟩, good⟩ := yes
      have ct : I.tag.read x = .root ∨ ∃ i, I.tag.read x = .far i := by
        cases eq : I.tag.read x <;> simp [eq, center] at cent ⊢
      obtain ⟨v, lv, adj, id⟩ := A.stars _ (row hx).1 ct _ e
      obtain ⟨lt, hit⟩ := inverse_ok inv lv
      refine ⟨_, lt, ?_, ?_⟩
      · have z := allN_ok good lt
        simpa [hit, adj] using z
      · simpa [use, hit] using id

/-! ### Enumerations -/

/-- An enumeration of a finite set `T` by the numbers below `n`. -/
structure Seq {X : Type*} (T : Finset X) (n : ℕ) where
  /-- The point of a number. -/
  val : ℕ → X
  mem : ∀ i, i < n → val i ∈ T
  inj : ∀ i, i < n → ∀ j, j < n → val i = val j → i = j
  onto : ∀ y ∈ T, ∃ i, i < n ∧ val i = y

/-- The enumeration given by a bijection. -/
noncomputable def Seq.ofEquiv {X : Type*} {T : Finset X} {n : ℕ} (fallback : X)
    (e : Fin n ≃ ↑T) : Seq T n where
  val i := if hi : i < n then (e ⟨i, hi⟩).val else fallback
  mem i hi := by simp [hi]
  inj i hi j hj eq := by
    simp only [hi, hj, ↓reduceDIte] at eq
    exact congrArg Fin.val (e.injective (Subtype.ext eq))
  onto y hy := by
    let i := e.symm ⟨y, hy⟩
    exact ⟨i, i.isLt, by simp [i]⟩

/-- An enumeration of a finite set in which two given distinct points come first and last. -/
theorem bookends {X : Type*} (T : Finset X) (a b : X) (ha : a ∈ T) (hb : b ∈ T) (ne : a ≠ b) :
    ∃ s : Seq T T.card, s.val 0 = a ∧ s.val (T.card - 1) = b := by
  classical
  have sz : 2 ≤ T.card := by
    have sub : {a, b} ⊆ T := insert_subset ha (singleton_subset_iff.mpr hb)
    simpa [ne] using card_le_card sub
  let first : Fin T.card := ⟨0, by omega⟩
  let last : Fin T.card := ⟨T.card - 1, by omega⟩
  have diff : first ≠ last := by
    intro h
    have := congrArg Fin.val h
    dsimp [last, first] at this
    omega
  let base : Fin T.card ≃ ↑T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let g := (Equiv.swap first (base.symm ⟨a, ha⟩)).trans base
  have head : g first = ⟨a, ha⟩ := by simp [g]
  let k := g.symm ⟨b, hb⟩
  have away : first ≠ k := by
    intro e
    have h : g first = ⟨b, hb⟩ := by
      rw [e]
      simp [k]
    exact ne (congrArg Subtype.val (head.symm.trans h))
  let e := (Equiv.swap last k).trans g
  have e₀ : e first = ⟨a, ha⟩ := by
    simpa [e, Equiv.swap_apply_of_ne_of_ne diff away] using head
  have e₁ : e last = ⟨b, hb⟩ := by simp [e, k]
  refine ⟨Seq.ofEquiv a e, ?_, ?_⟩
  · simpa [Seq.ofEquiv, first, show 0 < T.card by omega] using congrArg Subtype.val e₀
  · simpa [Seq.ofEquiv, last, show T.card - 1 < T.card by omega] using congrArg Subtype.val e₁

/-! ### Selections -/

/-- The shape of the far points with the graph `g` on `f` vertices: each far point has five
neighbours, of which those that are not far points are outside. -/
def sketchShape (f g : ℕ) : Shape :=
  ⟨f, g, fun i => 5 - (univ.filter (fun j : Fin f => edge g i j = true)).card⟩

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Enumerations of the neighbours of `x` (as a pentagon), of its far points (by the graph of
the shape) and of the outside neighbours of each far point, the first at `a` and the last at `b`
from `x`. -/
structure Selections (R : C.Rep X) (x : X) (D : Shape) where
  /-- The neighbours of `x`. -/
  near : Seq (shell R x 3) 5
  /-- The far points of `x`. -/
  far : Seq (shell R x 4) D.f
  /-- The outside neighbours of each far point. -/
  out : (i : ℕ) → (hi : i < D.f) → Seq ((shell R (far.val i) 3) \ shell R x 4) (D.lengths i)
  pentagon : ∀ i, i < 5 → ∀ j, j < 5 →
    R.L (near.val i) (near.val j) = if i = j then 0 else pent i j
  edges : ∀ i, i < D.f → ∀ j, j < D.f → (R.L (far.val i) (far.val j) = 3 ↔ edge D.graph i j = true)
  ends : ∀ i (hi : i < D.f), R.L x ((out i hi).val 0) = 1 ∧
    R.L x ((out i hi).val (D.lengths i - 1)) = 2

/-- Every chart of the far points has selections. -/
theorem select (R : C.Rep X) (x : X) {f g : ℕ} (B : Chart R x f g) :
    Nonempty (Selections R x (sketchShape f g)) := by
  let G := graph R laws
  let F := shell R x 4
  let nearSet := shell R x 3
  have nearCard : nearSet.card = 5 := degree_five R x
  let e : Fin 5 ≃ ↑nearSet := (Fintype.equivFinOfCardEq (by simpa using nearCard)).symm
  let L (i j : Fin 5) := R.L (e i).val (e j).val
  have hit (i : Fin 5) : R.L x (e i).val = 3 := (mem_filter.mp (e i).property).2
  have dif {i j : Fin 5} (h : i ≠ j) : (e i).val ≠ (e j).val :=
    fun z => h (e.injective (Subtype.ext z))
  have pal (i j : Fin 5) (ne : i ≠ j) : L i j = 1 ∨ L i j = 2 :=
    G.two _ _ _ (dif ne) (hit i) (hit j)
  have triangle (i j k : Fin 5) (ij : i ≠ j) (_ : j ≠ k) (_ : i ≠ k) :
      ¬(L i j = L j k ∧ L i j = L i k) := by
    rintro ⟨a, b⟩
    rcases pal i j ij with v | v
    · exact (G.triangle (e i).val (e j).val (e k).val).1 ⟨v, a.symm.trans v, b.symm.trans v⟩
    · exact (G.triangle (e i).val (e j).val (e k).val).2 ⟨v, a.symm.trans v, b.symm.trans v⟩
  obtain ⟨p, hp⟩ := renumber L (fun i j => G.sym _ _) (fun i => (R.eq_zero_iff _ _).2 rfl) pal
    triangle
  let near := Seq.ofEquiv x (p.trans e)
  have pentag (i) (hi : i < 5) (j) (hj : j < 5) :
      R.L (near.val i) (near.val j) = if i = j then 0 else pent i j := by
    have q := hp ⟨i, hi⟩ ⟨j, hj⟩
    simpa [near, Seq.ofEquiv, hi, hj, L, pentLabel, Fin.ext_iff] using q
  let far : Seq F f := {
    val := fun i => (B.point i).val
    mem := fun i _ => (B.point i).property
    inj := fun i hi j hj eq => B.inj i hi j hj (Subtype.ext eq)
    onto := by
      intro z hz
      obtain ⟨i, hi, q⟩ := (B.covers ⟨z, hz⟩).1 (Set.mem_univ _)
      exact ⟨i, hi, congrArg Subtype.val q⟩ }
  have edges (i) (hi : i < f) (j) (hj : j < f) :
      R.L (far.val i) (far.val j) = 3 ↔ edge g i j = true := by
    have h := B.fits i hi j hj
    change decide (R.L (B.point i).val (B.point j).val = 3) = edge g i j at h
    rw [← h, decide_eq_true_eq]
  let T (i) := shell R (far.val i) 3 \ F
  have size (i) (hi : i < f) : (T i).card = (sketchShape f g).lengths i := by
    let A := univ.filter (fun j : Fin f => edge g i j = true)
    let val (j : Fin f) := far.val j
    have inject : Function.Injective val := by
      intro u v eq
      exact Fin.ext (far.inj _ u.isLt _ v.isLt eq)
    have image : A.image val = shell R (far.val i) 3 ∩ F := by
      ext z
      constructor
      · intro h
        obtain ⟨j, hj, rfl⟩ := mem_image.mp h
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (edges i hi j j.isLt).2
          (mem_filter.mp hj).2⟩, far.mem _ j.isLt⟩
      · intro h
        obtain ⟨hz, hf⟩ := mem_inter.mp h
        obtain ⟨j, hj, rfl⟩ := far.onto z hf
        exact mem_image.mpr ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _,
          (edges i hi _ hj).1 (mem_filter.mp hz).2⟩, rfl⟩
    have count := card_sdiff_add_card_inter (shell R (far.val i) 3) F
    rw [← image, card_image_of_injective _ inject, degree_five R (far.val i)] at count
    change (T i).card + A.card = 5 at count
    change (T i).card = 5 - A.card
    omega
  have build (i) (hi : i < f) : ∃ s : Seq (T i) ((sketchShape f g).lengths i),
      R.L x (s.val 0) = 1 ∧ R.L x (s.val ((sketchShape f g).lengths i - 1)) = 2 := by
    have hu : R.L x (far.val i) = 4 := (mem_filter.mp (far.mem i hi)).2
    have pick (a : ℕ) (ha : a = 1 ∨ a = 2) : ∃ t ∈ T i, R.L x t = a := by
      have lim : a < C.k := by rcases ha with rfl | rfl <;> decide
      have cyc : C.cyc a 3 (R.L x (far.val i)) = true := by
        rw [hu]
        rcases ha with rfl | rfl <;> decide
      obtain ⟨t, left, right⟩ := R.wit x (far.val i) a 3 lim (by decide) cyc
      refine ⟨t, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (G.sym _ _).trans right⟩, ?_⟩,
        left⟩
      intro h
      have q : R.L x t = 4 := (mem_filter.mp h).2
      rcases ha with rfl | rfl <;> omega
    obtain ⟨a, am, av⟩ := pick 1 (Or.inl rfl)
    obtain ⟨b, bm, bv⟩ := pick 2 (Or.inr rfl)
    have ne : a ≠ b := by
      intro eq
      subst b
      omega
    rw [← size i hi]
    obtain ⟨s, h, k⟩ := bookends _ _ _ am bm ne
    exact ⟨s, by rwa [h], by rwa [k]⟩
  choose seq prop using build
  exact ⟨⟨near, far, fun i hi => seq i hi, pentag, edges, prop⟩⟩

theorem middleCode (a : Fin 5) (cy : C.cyc a 3 4 = true) : a.val = 1 ∨ a.val = 2 ∨ a.val = 4 := by
  revert a
  decide +kernel

theorem nearCode (a : Fin 5) (cy : C.cyc 3 a 4 = true) : a.val = 1 ∨ a.val = 2 ∨ a.val = 4 := by
  revert a
  decide +kernel

/-- Selections give a sketch frame. -/
theorem frame {R : C.Rep X} {x : X} {D : Shape} (H : Selections R x D) :
    Nonempty (SketchFrame D R) := by
  let G := graph R laws
  let n := H.near.val
  let f := H.far.val
  let o (i j : ℕ) := if h : i < D.f then (H.out i h).val j else x
  let point : Tag → X
    | .root => x
    | .near i => n i
    | .far i => f i
    | .outside i j => o i j
  have nc (i) (hi : i < 5) : R.L x (n i) = 3 := (mem_filter.mp (H.near.mem i hi)).2
  have fc (i) (hi : i < D.f) : R.L x (f i) = 4 := (mem_filter.mp (H.far.mem i hi)).2
  have om (i j) (hi : i < D.f) (hj : j < D.lengths i) :
      R.L (f i) (o i j) = 3 ∧ R.L x (o i j) ≠ 4 := by
    obtain ⟨inN, outF⟩ := mem_sdiff.mp ((H.out i hi).mem j hj)
    have eq : o i j = (H.out i hi).val j := by simp [o, hi]
    rw [eq]
    exact ⟨(mem_filter.mp inN).2, fun h => outF (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
  have oc (i j) (hi : i < D.f) (hj : j < D.lengths i) : R.L x (o i j) = 1 ∨ R.L x (o i j) = 2 := by
    have q := R.cyc x (f i) (o i j)
    rw [(G.sym _ _).trans (om i j hi hj).1, fc i hi] at q
    rcases middleCode ⟨_, R.lt x (o i j)⟩ q with h | h | h
    · exact .inl h
    · exact .inr h
    · exact ((om i j hi hj).2 h).elim
  have root (u) (hu : D.live u = true) : rootColor D u (R.L x (point u)) = true := by
    cases u with
    | root => simpa [point, rootColor] using (R.eq_zero_iff x x).2 rfl
    | near i => simpa [point, rootColor] using nc i (of_decide_eq_true hu)
    | far i => simpa [point, rootColor] using fc i (of_decide_eq_true hu)
    | outside i j =>
      obtain ⟨hi, hj⟩ := of_decide_eq_true hu
      have first (eq : j = 0) : R.L x (o i j) = 1 := by
        simpa [o, hi, eq] using (show R.L x ((H.out i hi).val 0) = 1 from (H.ends i hi).1)
      have last (eq : j + 1 = D.lengths i) : R.L x (o i j) = 2 := by
        have e : j = D.lengths i - 1 := by omega
        simpa [o, hi, e] using
          (show R.L x ((H.out i hi).val (D.lengths i - 1)) = 2 from (H.ends i hi).2)
      simp only [rootColor, point, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
      exact ⟨⟨oc i j hi hj, or_iff_not_imp_left.mpr (fun e => first (not_ne_iff.mp e))⟩,
        or_iff_not_imp_left.mpr (fun e => last (not_ne_iff.mp e))⟩
  have farPair (i j) (hi : i < D.f) (hj : j < D.f) :
      betweenFar D i j (R.L (f i) (f j)) = true := by
    by_cases eq : i = j
    · subst j
      simp [betweenFar, (R.eq_zero_iff _ _).2 rfl]
    by_cases e : edge D.graph i j = true
    · simp [betweenFar, eq, e, show R.L (f i) (f j) = 3 from (H.edges i hi j hj).2 e]
    have no3 : R.L (f i) (f j) ≠ 3 := fun h => e ((H.edges i hi j hj).1 h)
    have no0 : R.L (f i) (f j) ≠ 0 := fun h => eq (H.far.inj i hi j hj ((R.eq_zero_iff _ _).1 h))
    have no4 : R.L (f i) (f j) ≠ 4 := by
      intro h
      have q := R.cyc (f i) (f j) x
      rw [(G.sym _ _).trans (fc i hi), fc j hj, h] at q
      contradiction
    have b : R.L (f i) (f j) < 5 := R.lt _ _
    have h : R.L (f i) (f j) = 1 ∨ R.L (f i) (f j) = 2 := by omega
    simpa [betweenFar, eq, e] using h
  have noOF (i j k) (hi : i < D.f) (hj : j < D.f) (hk : k < D.lengths j) : f i ≠ o j k := by
    intro eq
    exact (om j k hj hk).2 (eq ▸ fc i hi)
  have fo (i j k) (hi : i < D.f) (hj : j < D.f) (hk : k < D.lengths j) :
      farOutside D i j (R.L (f i) (o j k)) = true := by
    by_cases same : i = j
    · subst j
      simp [farOutside, (om i k hi hk).1]
    by_cases adj : edge D.graph i j = true
    · have c : R.L (f j) (f i) = 3 := (G.sym _ _).trans ((H.edges i hi j hj).2 adj)
      have h := G.two _ _ _ (noOF i j k hi hj hk) c (om j k hj hk).1
      simpa [farOutside, same, adj] using h
    · have h := mt (R.eq_zero_iff (f i) (o j k)).1 (noOF i j k hi hj hk)
      simpa [farOutside, same, adj] using h
  have nf (i j) (hi : i < 5) (hj : j < D.f) :
      R.L (n i) (f j) = 1 ∨ R.L (n i) (f j) = 2 ∨ R.L (n i) (f j) = 4 := by
    have q := R.cyc x (f j) (n i)
    rw [nc i hi, fc j hj] at q
    exact nearCode ⟨_, R.lt _ _⟩ q
  have no_ (i j k) (hi : i < 5) (hj : j < D.f) (hk : k < D.lengths j) : R.L (n i) (o j k) ≠ 0 := by
    intro eq
    have v := (R.eq_zero_iff _ _).1 eq
    have h : R.L x (o j k) = 3 := v ▸ nc i hi
    rcases oc j k hj hk with p | p <;> omega
  have fits (s) (hs : D.live s = true) (t) (ht : D.live t = true) :
      sketchAllowed D s t (R.L (point s) (point t)) = true := by
    cases s with
    | root => cases t <;> exact root _ ht
    | near i =>
      have hi := of_decide_eq_true hs
      cases t with
      | root =>
        rw [G.sym]
        exact root _ hs
      | near j =>
        simp only [sketchAllowed, point, n, beq_iff_eq]
        exact H.pentagon i hi j (of_decide_eq_true ht)
      | far j => simpa [sketchAllowed, point, or_assoc] using nf i j hi (of_decide_eq_true ht)
      | outside j k =>
        obtain ⟨hj, hk⟩ := of_decide_eq_true ht
        simpa [sketchAllowed, point] using no_ i j k hi hj hk
    | far i =>
      have hi := of_decide_eq_true hs
      cases t with
      | root =>
        rw [G.sym]
        exact root _ hs
      | near j =>
        rw [G.sym]
        simpa [sketchAllowed, point, or_assoc] using nf j i (of_decide_eq_true ht) hi
      | far j => exact farPair _ _ hi (of_decide_eq_true ht)
      | outside j k =>
        obtain ⟨hj, hk⟩ := of_decide_eq_true ht
        exact fo _ _ _ hi hj hk
    | outside i k =>
      obtain ⟨hi, hk⟩ := of_decide_eq_true hs
      cases t with
      | root =>
        rw [G.sym]
        exact root _ hs
      | near j =>
        rw [G.sym]
        simpa [sketchAllowed, point] using no_ j i k (of_decide_eq_true ht) hi hk
      | far j =>
        rw [G.sym]
        exact fo _ _ _ (of_decide_eq_true ht) hi hk
      | outside j l =>
        obtain ⟨hj, hl⟩ := of_decide_eq_true ht
        by_cases same : i = j
        · subst j
          by_cases eq : k = l
          · subst l
            simp [sketchAllowed, (R.eq_zero_iff _ _).2 rfl]
          · have ne : o i k ≠ o i l := by
              intro h
              apply eq
              apply (H.out i hi).inj _ hk _ hl
              simpa [o, hi] using h
            have z := G.two _ _ _ ne (om i k hi hk).1 (om i l hi hl).1
            simpa [sketchAllowed, eq, point] using z
        · simp [sketchAllowed, same]
  refine ⟨⟨point, ?_, fits, ?_, G.sym, rfl⟩⟩
  · intro y
    by_cases eq : x = y
    · exact ⟨.root, rfl, eq⟩
    have nz := mt (R.eq_zero_iff x y).1 eq
    have b : R.L x y < 5 := R.lt _ _
    by_cases a : R.L x y = 3
    · obtain ⟨i, hi, v⟩ := H.near.onto y (mem_filter.mpr ⟨mem_univ _, a⟩)
      exact ⟨.near i, decide_eq_true hi, v⟩
    by_cases d : R.L x y = 4
    · obtain ⟨i, hi, v⟩ := H.far.onto y (mem_filter.mpr ⟨mem_univ _, d⟩)
      exact ⟨.far i, decide_eq_true hi, v⟩
    have m : R.L x y = 1 ∨ R.L x y = 2 := by omega
    obtain ⟨z, lo, ro⟩ := R.wit x y 4 3 (by decide) (by decide)
      (by rcases m with m | m <;> rw [m] <;> decide)
    obtain ⟨i, hi, v⟩ := H.far.onto z (mem_filter.mpr ⟨mem_univ _, lo⟩)
    have sub : y ∈ shell R (f i) 3 \ shell R x 4 :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (show R.L (f i) y = 3 by
        change R.L (H.far.val i) y = 3
        rwa [v])⟩, fun h => d (mem_filter.mp h).2⟩
    obtain ⟨j, hj, vv⟩ := (H.out i hi).onto y sub
    exact ⟨.outside i j, decide_eq_true ⟨hi, hj⟩, by simpa [point, o, hi] using vv⟩
  · intro t lt z y lab
    rcases z with rfl | ⟨i, rfl⟩
    · obtain ⟨i, hi, eq⟩ := H.near.onto y (mem_filter.mpr ⟨mem_univ _, lab⟩)
      exact ⟨.near i, decide_eq_true hi, rfl, eq⟩
    · have hi := of_decide_eq_true lt
      by_cases hf : y ∈ shell R x 4
      · obtain ⟨j, hj, eq⟩ := H.far.onto y hf
        exact ⟨.far j, decide_eq_true hj, (H.edges i hi j hj).1 (eq ▸ lab), eq⟩
      · obtain ⟨j, hj, eq⟩ :=
          (H.out i hi).onto y (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, lab⟩, hf⟩)
        exact ⟨.outside i j, decide_eq_true ⟨hi, hj⟩, by simp [neighbor],
          by simpa [point, o, hi] using eq⟩

end Bounded2997

end Cslib.RelationAlgebra
