/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/
module

public import Solution.Theory.Blocks.Reduction

/-!
# Changing the reference pair in 1020

Choose two points of a second block. Their profiles form a two-by-two
matrix of colours. Reading it in the other direction transposes the
matrix and takes converses. Every point in a third block now has two
profiles, and we must be able to account for all four of its edges
using the two sets of profile data.
-/

@[expose] public section
namespace RACatalog.S2N1.Blocks
open Many Chart

/-- An ordered pair of distinct points of one block. -/
structure Pair (X : Type) where
  R : Chart X plain
  x : X
  y : X
  same : R.block x = R.block y
  diff : x ≠ y

namespace Pair
variable {X : Type} (M : Pair X)

abbrev Block := M.R.Exterior M.x

def view := M.R.frame M.x M.y M.same M.diff

def row (z : X) := pack (M.R.col M.x z) (M.R.col M.y z)

theorem external (i : M.Block) : M.R.block M.x ≠ i.val := by
  obtain ⟨u, p⟩ := i.property
  rw [← p]
  exact u.property

def atBlock {b : Set X} (z : X) (e : M.R.block z = b) (h : M.R.block M.x ≠ b) :
    M.Block := ⟨b, ⟨z, by rwa [e]⟩, e⟩

theorem occurs {i : M.Block} {p : Profile} :
    V M.view i p ↔ ∃ z, M.R.block z = i.val ∧ M.row z = p := by
  constructor
  · rintro ⟨u, e, h⟩
    exact ⟨u.val, congrArg Subtype.val e, h⟩
  · rintro ⟨z, e, h⟩
    exact ⟨⟨z, by rw [e]; exact M.external i⟩, Subtype.ext e, h⟩

theorem connects {i j : M.Block} {p q : Profile} {h : Hue} (u v : X)
    (a : M.R.block u = i.val) (b : M.R.block v = j.val)
    (c : M.row u = p) (d : M.row v = q) (e : M.R.col u v = h) :
    E M.view i j p q h :=
  ⟨⟨u, by rw [a]; exact M.external i⟩, ⟨v, by rw [b]; exact M.external j⟩,
    Subtype.ext a, Subtype.ext b, c, d, e⟩

theorem target {i j : M.Block} {p q : Profile} {h : Hue} (e : E M.view i j p q h) :
    V M.view j q := by
  obtain ⟨_, v, _, hv, _, g, _⟩ := e.exists_edge
  exact ⟨v, hv, g⟩

/- Both exchanging the anchors and reversing all arrows preserve the hypotheses. -/

def sign (s : Bool) (a : Hue) : Hue := if s then -a else a

theorem twice (s : Bool) (a : Hue) : sign s (sign s a) = a := by
  cases s <;> simp [sign]

theorem neg (s : Bool) (a b c : Hue) : plain (sign s a) (sign s b) (sign s c) = plain a b c :=
  (by decide +kernel : ∀ t i j k, plain (sign t i) (sign t j) (sign t k) = plain i j k) s a b c

def signed (R : Chart X plain) (s : Bool) : Chart X plain where
  block := R.block
  col x y := sign s (R.col x y)
  reverse x y xy := by rw [R.reverse _ _ xy]; cases s <;> rfl
  legal x y z xy xz yz := by rw [neg]; exact R.legal x y z xy xz yz
  cross x y h a xy t := by
    have f := neg s (sign s (R.col x y)) h a
    rw [twice, t] at f
    obtain ⟨z, u, v, l, r⟩ := R.cross _ _ _ _ xy f
    exact ⟨z, u, v, by rw [l, twice], by rw [r, twice]⟩
  internal x y a b xy n := by
    obtain ⟨z, u, l, r⟩ := R.internal x y (sign s a) (sign s b) xy n
    exact ⟨z, u, by rw [l, twice], by rw [r, twice]⟩
  across x y h xy := by
    obtain ⟨z, u, c⟩ := R.across x y (sign s h) xy
    exact ⟨z, u, by rw [c, twice]⟩
  three := R.three

def change (s r : Bool) : Pair X where
  R := signed M.R s
  x := if r then M.y else M.x
  y := if r then M.x else M.y
  same := by cases r <;> first | exact M.same | exact M.same.symm
  diff := by cases r <;> first | exact M.diff | exact M.diff.symm

def move (s r : Bool) (i : M.Block) : (M.change s r).Block := by
  refine ⟨i.val, ?_⟩
  obtain ⟨u, e⟩ := i.property
  refine ⟨⟨u.val, ?_⟩, e⟩
  change M.R.block (if r then M.y else M.x) ≠ M.R.block u.val
  split
  · rw [← M.same]; exact u.property
  · exact u.property

def perm (s r : Bool) (p : Profile) : Profile :=
  pack (sign s (coord p (if r then 1 else 0))) (sign s (coord p (if r then 0 else 1)))

theorem moved (s r : Bool) (i : M.Block) : (M.move s r i).val = i.val := rfl

theorem move_ne (s r : Bool) {i j : M.Block} (e : i ≠ j) :
    M.move s r i ≠ M.move s r j := by
  intro h
  have t := congrArg Subtype.val h
  rw [moved, moved] at t
  exact e (Subtype.ext t)

theorem move_iff (s r : Bool) (i : M.Block) (p : Profile) :
    V (M.change s r).view (M.move s r i) p ↔ V M.view i (perm s r p) := by
  rw [occurs, occurs, moved]
  refine exists_congr fun z => and_congr Iff.rfl ?_
  have inv : ∀ s r p, perm s r (perm s r p) = p := by decide +kernel
  have f : (M.change s r).row z = perm s r (M.row z) := by
    cases r <;> simp [row, change, signed, perm, unpack]
  rw [f]
  exact ⟨fun e => by rw [← e, inv], fun e => by rw [e, inv]⟩

/-- The two rows of the transposed rectangle, with arrows reversed. -/
def trans (u v : Profile) (d : Fin 2) :=
  pack (-coord u d) (-coord v d)

structure Rectangle (i : M.Block) (u v : Profile) where
  l : X
  r : X
  left : M.R.block l = i.val
  right : M.R.block r = i.val
  pl : M.row l = u
  pr : M.row r = v
  diff : l ≠ r

variable {M} {i j k : M.Block} {u v : Profile}

theorem rectangle (d : u ≠ v) (x : V M.view i u) (y : V M.view i v) :
    Nonempty (M.Rectangle i u v) := by
  obtain ⟨l, a, b⟩ := M.occurs.mp x
  obtain ⟨r, c, e⟩ := M.occurs.mp y
  exact ⟨l, r, a, c, b, e, fun eq => d (by rw [← b, eq, e])⟩

namespace Rectangle

variable (T : M.Rectangle i u v)

def other : Pair X := ⟨M.R, T.l, T.r, T.left.trans T.right.symm, T.diff⟩

def orig : T.other.Block :=
  T.other.atBlock M.x (b := M.R.block M.x) rfl (by
    change M.R.block T.l ≠ M.R.block M.x
    rw [T.left]; exact (M.external i).symm)

def shared (ij : i ≠ j) : T.other.Block := by
  refine ⟨j.val, ?_⟩
  obtain ⟨z, e⟩ := j.property
  refine ⟨⟨z.val, ?_⟩, e⟩
  change M.R.block T.l ≠ M.R.block z.val
  rw [T.left, e]
  exact fun h => ij (Subtype.ext h)

theorem orig_ne (ij : i ≠ j) : T.orig ≠ T.shared ij :=
  fun e => M.external j (congrArg Subtype.val e)

theorem shared_ne (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    T.shared ij ≠ T.shared ik := by
  intro e
  have h := congrArg Subtype.val e
  exact jk (Subtype.ext h)

theorem oldX : T.other.row M.x = trans u v 0 := by
  have a : M.R.block M.x ≠ M.R.block T.l := by rw [T.left]; exact M.external i
  have b : M.R.block M.x ≠ M.R.block T.r := by rw [T.right]; exact M.external i
  change pack (M.R.col T.l M.x) (M.R.col T.r M.x) = _
  rw [M.R.reverse _ _ a, M.R.reverse _ _ b]
  simp only [← T.pl, ← T.pr]
  simp [row, trans, unpack]

theorem oldY : T.other.row M.y = trans u v 1 := by
  have a : M.R.block M.y ≠ M.R.block T.l := by rw [T.left, ← M.same]; exact M.external i
  have b : M.R.block M.y ≠ M.R.block T.r := by rw [T.right, ← M.same]; exact M.external i
  change pack (M.R.col T.l M.y) (M.R.col T.r M.y) = _
  rw [M.R.reverse _ _ a, M.R.reverse _ _ b]
  simp only [← T.pl, ← T.pr]
  simp [row, trans, unpack]

theorem origX : (¬ V T.other.view T.orig (trans u v 0)) → False :=
  positive (T.other.occurs.mpr ⟨M.x, rfl, T.oldX⟩)

theorem origY : (¬ V T.other.view T.orig (trans u v 1)) → False :=
  positive (T.other.occurs.mpr ⟨M.y, M.same.symm, T.oldY⟩)

/-- The same point in a third block has a profile in each description. -/
structure Joint (j : M.Block) (p q : Profile) : Prop where
  point : ∃ z, M.R.block z = j.val ∧ M.row z = p ∧ T.other.row z = q

def compatible (u v p q : Profile) :=
  link plain u p (coord q 0) && link plain v p (coord q 1)

theorem compat (ij : i ≠ j) {z : X} (e : M.R.block z = j.val) :
    compatible u v (M.row z) (T.other.row z) := by
  have a : M.R.block T.l ≠ M.R.block z := by
    rw [T.left, e]; exact fun h => ij (Subtype.ext h)
  have b : M.R.block T.r ≠ M.R.block z := by
    rw [T.right, e]; exact fun h => ij (Subtype.ext h)
  have xl : M.R.block M.x ≠ M.R.block T.l := by rw [T.left]; exact M.external i
  have xr : M.R.block M.x ≠ M.R.block T.r := by rw [T.right]; exact M.external i
  have xz : M.R.block M.x ≠ M.R.block z := by rw [e]; exact M.external j
  have t := M.R.legal _ _ _ xl xz a
  have s := M.R.legal _ _ _ xr xz b
  rw [M.same] at xl xr xz
  have t' := M.R.legal _ _ _ xl xz a
  have s' := M.R.legal _ _ _ xr xz b
  simp only [← T.pl, ← T.pr]
  simp [compatible, row, other, link, unpack, t, s, t', s']

theorem project (ij : i ≠ j) (p : Profile) : V M.view j p →
    Alts ((List.finRange 9).filter (compatible u v p)) (T.Joint j p) := by
  intro x
  obtain ⟨z, e, rfl⟩ := M.occurs.mp x
  exact offer (x := T.other.row z) (by simp [T.compat ij e]) ⟨z, e, rfl, rfl⟩

theorem projectOther (ij : i ≠ j) (q : Profile) : V T.other.view (T.shared ij) q →
    Alts ((List.finRange 9).filter fun p => compatible u v p q) (fun p => T.Joint j p q) := by
  intro x
  obtain ⟨z, e, rfl⟩ := T.other.occurs.mp x
  change M.R.block z = j.val at e
  exact offer (x := M.row z) (by simp [T.compat ij e]) ⟨z, e, rfl, rfl⟩

theorem fst (_ij : i ≠ j) (p q : Profile) : T.Joint j p q →
    (¬ E M.view i j u p (coord q 0)) → False := by
  rintro ⟨z, e, rfl, rfl⟩
  exact positive (M.connects T.l z T.left e T.pl rfl (by simp [other, row, unpack]))

theorem snd (_ij : i ≠ j) (p q : Profile) : T.Joint j p q →
    (¬ E M.view i j v p (coord q 1)) → False := by
  rintro ⟨z, e, rfl, rfl⟩
  exact positive (M.connects T.r z T.right e T.pr rfl (by simp [other, row, unpack]))

theorem fstOther (ij : i ≠ j) (p q : Profile) : T.Joint j p q →
    (¬ E T.other.view T.orig (T.shared ij) (trans u v 0) q (coord p 0)) → False := by
  rintro ⟨z, e, rfl, rfl⟩
  exact positive (T.other.connects M.x z rfl e T.oldX rfl (by simp [other, row, unpack]))

theorem sndOther (ij : i ≠ j) (p q : Profile) : T.Joint j p q →
    (¬ E T.other.view T.orig (T.shared ij) (trans u v 1) q (coord p 1)) → False := by
  rintro ⟨z, e, rfl, rfl⟩
  exact positive (T.other.connects M.y z M.same.symm e T.oldY rfl (by simp [other, row, unpack]))

end Rectangle
end Pair
end RACatalog.S2N1.Blocks
