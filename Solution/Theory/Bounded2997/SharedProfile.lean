/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997.SharedBoard

/-!
# Profiles of shared frames of $2997_{3013}$

The atoms from the root to the five neighbours of a far point in a shared frame of
$2997_{3013}$ (`Solution.Theory.Bounded2997.SharedBoard`) are `Balanced`: both `a` and `b` occur,
and no three of them are equal, since three neighbours of a far point at `a` from the root would
be joined pairwise by `b` (`balanced`). This bounds the profiles of a frame: for the graph of
`SixThree` (six far points, four shared points) there are sixteen (`SixThree.classify`).

The boards can also be checked up to exchanging the atoms `a` and `b` (`recolor`,
`coloredModel`), with the atoms from the root fixed by a profile (`checkColors`).

The method is due to another agent of this project.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded2997

open Bounded Finset

/-- The five entries of every row name the complete c-neighborhood of one far point. -/
structure Rows {f k : ℕ} (P : Pairs f k) (g : ℕ) where
  name : Fin f → Fin 5 → Name f k
  listed : ∀ i j, live P g (name i j) ∧ spoke P g i (name i j)
  separate : ∀ i j l, j ≠ l → ¬mayAgree (name i j) (name i l)
  exhaustive : ∀ i t, live P g t → spoke P g i t → ∃ j, name i j = t

def Balanced (c : Fin 5 → ℕ) := ∀ a : Fin 2,
  (∃ j, c j = a.val + 1) ∧
  ∀ j l v : Fin 5, j ≠ l → l ≠ v → j ≠ v → c j = a.val + 1 → c l = a.val + 1 → c v ≠ a.val + 1
instance (c) : Decidable (Balanced c) := by unfold Balanced; infer_instance

theorem balanced {f k P g Q} {X : Type*} {R : C.Rep X}
    (F : SharedFrame (f := f) (k := k) R P g Q) (rows : Rows P g) (i : Fin f) :
    Balanced (fun j => Q.color (rows.name i j)) := by
  let G := graph R laws
  let v (j : Fin 5) := F.pt (rows.name i j)
  have inj : Function.Injective v := by
    intro j l eq; by_contra ne
    exact rows.separate i j l ne (F.unique _ _ (rows.listed i j).1 (rows.listed i l).1 eq)
  have mem (j : Fin 5) : R.L (F.pt (.far i)) (v j) = 3 := by
    have h := (rows.listed i j).2
    have ht := (rows.listed i j).1
    cases eq : rows.name i j with
    | far s => rw [eq] at h; exact (show R.L (F.pt (.far i)) (F.pt
        (rows.name i j)) = 3 by rw [eq]; exact (F.farEdge i s).2 h)
    | joint s => rw [eq] at h; exact (show R.L (F.pt (.far i)) (F.pt
        (rows.name i j)) = 3 by rw [eq]; exact (F.jointEdge i s).2 h)
    | privatePt s d =>
      rw [eq] at h ht; change i = s at h; subst s
      exact (show R.L (F.pt (.far i)) (F.pt
          (rows.name i j)) = 3 by rw [eq]; exact F.privEdge i d ht)
    | _ => simp [eq, spoke] at h
  have root (j : Fin 5) : R.L (F.pt .root) (v j) = Q.color (rows.name i j) := F.rootColor _
      (rows.listed i j).1
  intro a
  have col : a.val + 1 = 1 ∨ a.val + 1 = 2 := by omega
  constructor
  · have h : R.L (F.pt .root) (F.pt (.far i)) = 4 := F.rootColor _ trivial
    obtain ⟨w, hw, iw⟩ := R.wit (F.pt .root) (F.pt (.far i)) (a.val + 1) 3
        (by change a.val + 1 < 5; omega) (by decide)
      (by rw [h]; rcases col with e | e <;> rw [e] <;> decide)
    obtain ⟨t, lt, s, e⟩ := F.farOnto i w ((G.sym _ _).trans iw)
    obtain ⟨j, id⟩ := rows.exhaustive i t lt s
    exact ⟨j, by change Q.color (rows.name i j) = _; rw [id, ←F.rootColor _ lt, e, hw]⟩
  · intro j l b jl lb jb ca cb cc
    have other {u v' : Fin 5} (ne : u ≠ v') (p : Q.color (rows.name i u) = a.val + 1)
        (q : Q.color (rows.name i v') = a.val + 1) :
        R.L (v u) (v v') = 3 - (a.val + 1) := by
      have d := G.two _ _ _ (inj.ne ne) (mem u) (mem v')
      have tri := R.cyc (v u) (v v') (F.pt .root)
      rw [G.sym _ (F.pt .root), root, root, p, q] at tri
      rcases d with d | d <;> rcases col with h | h <;> rw [h, d] at tri <;>
        first | contradiction | rw [h, d]
    have l1 := other jl ca cb; have l2 := other lb cb cc; have l3 := other jb ca cc
    have bad := G.triangle (v j) (v l) (v b)
    rcases col with h | h
    · rw [h] at l1 l2 l3; exact bad.2 ⟨l1, l2, l3⟩
    · rw [h] at l1 l2 l3; exact bad.1 ⟨l1, l2, l3⟩



def flip (s : Bool) (a : ℕ) := if s then (if a = 1 then 2 else if a = 2 then 1 else a) else a
theorem undo (s : Bool) (a : ℕ) : flip s (flip s a) = a := by
  by_cases one : a = 1
  · subst a; cases s <;> rfl
  by_cases two : a = 2
  · subst a; cases s <;> rfl
  cases s <;> simp [flip, one, two]
theorem flip0 (s) (a : ℕ) : flip s a = 0 ↔ a = 0 := by
  by_cases h : a = 1
  · subst a; cases s <;> decide
  by_cases h2 : a = 2
  · subst a; cases s <;> decide
  cases s <;> simp [flip, h, h2]
theorem flip3 (s) (a : ℕ) : flip s a = 3 ↔ a = 3 := by
  by_cases h : a = 1
  · subst a; cases s <;> decide
  by_cases h2 : a = 2
  · subst a; cases s <;> decide
  cases s <;> simp [flip, h, h2]
theorem small (s : Bool) (a : Fin 5) : flip s a < 5 := by revert s a; decide
theorem cycles (s : Bool) (a b c : Fin 5) :
    C.cyc (flip s a) (flip s b) (flip s c) = C.cyc a b c := by revert s a b c; decide +kernel

def recolor {X : Type*} (R : C.Rep X) (s : Bool) : C.Rep X where
  L x y := flip s (R.L x y)
  lt x y := small s ⟨_, R.lt x y⟩
  eq_zero_iff x y := (flip0 s _).trans (R.eq_zero_iff x y)
  cyc x y z := (cycles s ⟨_, R.lt x z⟩ ⟨_, R.lt z y⟩ ⟨_, R.lt x y⟩).trans (R.cyc _ _ _)
  wit x y a b ha hb h := by
    have e := cycles s ⟨flip s a, small s ⟨a, ha⟩⟩ ⟨flip s b, small s ⟨b, hb⟩⟩ ⟨_, R.lt x y⟩
    change C.cyc (flip s (flip s a)) (flip s (flip s b)) (flip s (R.L x y)) = _ at e
    rw [undo, undo] at e
    obtain ⟨z, hz, ez⟩ := R.wit x y (flip s a) (flip s b) (small s ⟨_, ha⟩) (small s ⟨_, hb⟩)
        (e ▸ h)
    exact ⟨z, hz ▸ undo s a, ez ▸ undo s b⟩

def colorsFit {f k} (h : Name f k → ℕ) (t u : Name f k) (c : ℕ) :=
  (t = .root → c = h u) ∧ (u = .root → c = h t) ∧ (c = 0 → h t = h u)
instance {f k} (h : Name f k → ℕ) (t u c) : Decidable (colorsFit h t u c)
    := by unfold colorsFit; infer_instance

def checkColors {f k P g B} (I : SharedIndex f k P g B) (h : Name f k → ℕ) (s : Bool) :=
  ∀ u v : Fin B.n, ∀ c : Fin 5, sharedAllowed P g (I.tag u) (I.tag v) c = true →
    colorsFit h (I.tag u) (I.tag v) c → B.allowed C u v (flip s c) = true
instance {f k P g B} (I : SharedIndex f k P g B) (h s) : Decidable (checkColors I h s)
    := by unfold checkColors; infer_instance

/-- A shared frame gives a model of a board for the representation with `a` and `b` exchanged
when `s` holds, if the board passes the checks with the atoms from the root given by `h`. -/
def coloredModel {f k : ℕ} {P : Pairs f k} {g : ℕ} {B : Board} (I : SharedIndex f k P g B)
    {X : Type*} {R : C.Rep X} {Q : Profile f k} (F : SharedFrame R P g Q) (h : Name f k → ℕ)
    (s : Bool) (assign : ∀ t, live P g t → Q.color t = h t) (checks : checkColors I h s)
    (star : sharedStars I) : B.Model C (recolor R s) := by
  let G := graph R laws
  let use (n : ℕ) := if h : n < B.n then F.pt (I.tag ⟨n, h⟩) else F.pt .root
  refine ⟨use, ?_, ?_, fun x y => congrArg (flip s) (G.sym x y), ?_⟩
  · intro z
    obtain ⟨t, ht, e⟩ := F.covers z
    obtain ⟨i, z⟩ := I.onto t ht
    exact ⟨i, i.isLt, by simp [use, i.isLt, z, e]⟩
  · intro x y hx hy
    let i : Fin B.n := ⟨x, hx⟩
    let j : Fin B.n := ⟨y, hy⟩
    have hue (t : Fin B.n) : R.L (F.pt .root) (F.pt (I.tag t)) = h (I.tag t) :=
      (F.rootColor _ (I.valid t)).trans (assign _ (I.valid t))
    have cond : colorsFit h (I.tag i) (I.tag j) (R.L (F.pt (I.tag i)) (F.pt (I.tag j))) := by
      refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
      · rw [q]
        exact hue j
      · rw [q, G.sym]
        exact hue i
      · exact (hue i).symm.trans
          ((congrArg (R.L (F.pt .root)) ((R.eq_zero_iff _ _).1 q)).trans (hue j))
    simpa only [recolor, use, hx, hy, ↓reduceDIte] using
      checks i j ⟨_, R.lt _ _⟩ (allowed_ok F (I.valid i) (I.valid j)) cond
  · intro x a hx ha active t hit
    let i : Fin B.n := ⟨x, hx⟩
    obtain ⟨j, hj, mem⟩ := active
    obtain ⟨av, ct, all⟩ := star i ⟨a, ha⟩ ⟨⟨j, hj⟩, mem⟩
    have eq : R.L (F.pt (I.tag i)) t = 3 :=
      (flip3 s _).1 (by simpa [recolor, use, hx, i] using hit.trans av)
    have dest : ∃ u, live P g u ∧ neigh P g (I.tag i) u = true ∧ F.pt u = t := by
      cases tag : I.tag i with
      | root =>
        rw [tag] at eq
        obtain ⟨z, hz⟩ := F.nearOnto t eq
        exact ⟨.near z, trivial, rfl, hz⟩
      | far t =>
        rw [tag] at eq
        obtain ⟨u, hu, sp, e⟩ := F.farOnto t _ eq
        exact ⟨u, hu, decide_eq_true sp, e⟩
      | _ => simp [tag, sharedCenter] at ct
    obtain ⟨u, hu, n, e⟩ := dest
    obtain ⟨z, hz⟩ := I.onto u hu
    exact ⟨z, z.isLt, all z (hz ▸ n), by simp [use, z.isLt, hz, e]⟩

def localColor {f k} (mark : Fin k → Bool) (level : ℕ) : Name f k → ℕ
  | .root => 0 | .near _ => 3 | .far _ => 4
  | .joint j => if mark j then 1 else 2
  | .privatePt _ j => if j < level then 1 else 2

theorem at_row {f k g} {P : Pairs f k} {Q : Profile f k} (rows : Rows P g)
    {mark : Fin k → Bool} (eq : ∀ j, Q.colors j = mark j) (i : Fin f) (j : Fin 5) :
    Q.color (rows.name i j) = localColor mark (min (Q.low i) (privateCount P g i))
        (rows.name i j) := by
  have ⟨lv, sp⟩ := rows.listed i j
  cases tag : rows.name i j with
  | joint s => simp [Profile.color, localColor, eq]
  | privatePt v t =>
    rw [tag] at lv sp; change i = v at sp; subst v
    change t < privateCount P g i at lv
    simp [Profile.color, localColor, lt_min_iff, lv]
  | _ => rfl

theorem assignment {f k g} {P : Pairs f k} {Q : Profile f k}
    (K : Profile f k) (same : ∀ j, Q.colors j = K.colors j)
    (sizes : ∀ i, min (Q.low i) (privateCount P g i) = K.low i) :
    ∀ t, live P g t → Q.color t = K.color t := by
  intro t ht
  cases t with
  | joint j => simp [Profile.color, same]
  | privatePt i j =>
    change j < privateCount P g i at ht
    simp [Profile.color, ←sizes, lt_min_iff, ht]
  | _ => rfl

namespace SixThree

abbrev P : Pairs 6 4 := ⟨![0, 0, 1, 1], ![2, 3, 2, 3]⟩
abbrev g : ℕ := 0x70030000000000
def names (i : Fin 6) : Fin 5 → Name 6 4 := (![![.far 4, .joint 0, .joint 1,
    .privatePt 0 0, .privatePt 0 1], ![.far 4, .joint 2, .joint 3, .privatePt 1 0,
        .privatePt 1 1], ![.far 5, .joint 0, .joint 2, .privatePt 2 0, .privatePt 2 1], ![.far 5,
            .joint 1, .joint 3, .privatePt 3 0, .privatePt 3 1], ![.far 0, .far 1, .far 5,
                .privatePt 4 0, .privatePt 4 1], ![.far 2, .far 3, .far 4, .privatePt 5 0,
                    .privatePt 5 1]] : Fin 6 → _) i
def rows : Rows P g where
  name := names
  listed := by decide +kernel
  separate := by decide +kernel
  exhaustive := by
    intro i t ht sp; cases t with
    | root => contradiction
    | near _ => contradiction
    | far v => exact (by decide +kernel : ∀ i v : Fin 6, spoke P g i (.far v) → ∃ j,
        names i j = .far v) i v sp
    | joint v => exact (by decide +kernel : ∀ i : Fin 6, ∀ v : Fin 4, spoke P g i (.joint v)
        → ∃ j, names i j = .joint v) i v sp
    | privatePt u h =>
      exact (by decide +kernel : ∀ i u : Fin 6, ∀ h : Fin (privateCount P g u), spoke P g i
          (.privatePt u h) → ∃ j, names i j = .privatePt u h) i u ⟨h, ht⟩ sp
def K (m : Fin 16) : Profile 6 4 :=
  ⟨fun s => m.val.testBit s.val, (![![2, 2, 2, 2, 1, 1], ![1, 2, 1, 2, 1, 1], ![1, 2, 2, 1, 1, 1],
      ![0, 2, 1, 1, 1, 1], ![2, 1, 1, 2, 1, 1], ![1, 1, 0, 2, 1, 1], ![1, 1, 1, 1, 1, 1], ![0, 1,
          0, 1, 1, 1], ![2, 1, 2, 1, 1, 1], ![1, 1, 1, 1, 1, 1], ![1, 1, 2, 0, 1, 1], ![0, 1, 1,
              0, 1, 1], ![2, 0, 1, 1, 1, 1], ![1, 0, 0, 1, 1, 1], ![1, 0, 1, 0, 1, 1], ![0, 0, 0,
                  0, 1, 1]] : Fin 16 → Fin 6 → ℕ) m⟩
theorem levels : ∀ m : Fin 16, ∀ i : Fin 6, ∀ l : Fin 3,
   Balanced (fun j => localColor (K m).colors l (rows.name i j)) → l.val = (K m).low i
       := by decide +kernel
theorem classify {X : Type*} {R : C.Rep X} {Q} (F : SharedFrame R P g Q) :
    ∃ m : Fin 16, ∀ t, live P g t → Q.color t = (K m).color t := by
  have bits : ∀ w : Fin 4 → Bool, ∃ m : Fin 16, ∀ s, w s = m.val.testBit s.val := by decide +kernel
  obtain ⟨m, hm⟩ := bits Q.colors
  refine ⟨m, assignment (K m) hm ?_⟩
  intro i
  have bound : privateCount P g i ≤ 2 := (by decide +kernel : ∀ i : Fin 6, privateCount P g i ≤ 2) i
  let l := min (Q.low i) (privateCount P g i)
  have lt : l < 3 := by dsimp [l]; omega
  apply levels m i ⟨l, lt⟩
  have eq : (fun j => Q.color (rows.name i j)) = (fun j => localColor (K m).colors l
      (rows.name i j)) :=
    funext (at_row rows hm i)
  rw [←eq]; exact balanced F rows i

end SixThree

end Bounded2997

end Cslib.RelationAlgebra
