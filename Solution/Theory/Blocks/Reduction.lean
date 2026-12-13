/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/
module

import Mathlib.Tactic.FinCases
public import Solution.Theory.Blocks.Chart
public import Solution.Theory.Blocks.Three
public import Solution.Theory.Blocks.Many

/-!
# Reduction of 1020 and 1041 to a rainbow-free three-block chart

The exterior-block argument shows that the two blocks outside any fixed
block exhaust its complement. Around the resulting triangle of blocks
we change the names of the colours so that legality just excludes
triangles of three different colours.
-/

@[expose] public section

namespace RACatalog.S2N1.Blocks.Chart
open Many

variable {X : Type} {F : Table} (R : Chart X F)

def Outside (x : X) := {y : X // R.block x ≠ R.block y}

def Exterior (x : X) := {b : Set X // ∃ y : R.Outside x, R.block y.val = b}

def place {x : X} (y : R.Outside x) : R.Exterior x :=
  ⟨R.block y.val, y, rfl⟩

theorem apart {x : X} {u v : R.Outside x} (h : R.place u ≠ R.place v) :
    R.block u.val ≠ R.block v.val := fun e => h (Subtype.ext e)

def pack (a b : Hue) : Profile := ⟨3 * a.val + b.val, by omega⟩

theorem unpack (a b : Hue) (d : Fin 2) :
    coord (pack a b) d = if d = 0 then a else b :=
  (by decide +kernel : ∀ i j : Hue, ∀ e : Fin 2,
    coord (pack i j) e = if e = 0 then i else j) a b d

def frame (x y : X) (xy : R.block x = R.block y) (ne : x ≠ y) :
    Frame (R.Outside x) (R.Exterior x) F where
  block := R.place
  profile u := pack (R.col x u.val) (R.col y u.val)
  edge u v := R.col u.val v.val
  reverse u v h := R.reverse _ _ (R.apart h)
  legal u v h := by
    have t := R.legal x u.val v.val u.property v.property (R.apart h)
    have s := R.legal y u.val v.val (xy ▸ u.property) (xy ▸ v.property) (R.apart h)
    simp [link, unpack, t, s]
  triangle _ _ _ uv uw vw := R.legal _ _ _ (R.apart uv) (R.apart uw) (R.apart vw)
  allProfiles p := by
    obtain ⟨z, hz, a, b⟩ := R.internal x y (coord p 0) (coord p 1) xy ne
    refine ⟨⟨z, hz⟩, ?_⟩
    change pack (R.col x z) (R.col y z) = p
    rw [a, b]
    exact (by decide +kernel : ∀ i : Profile, pack (coord i 0) (coord i 1) = i) p
  allColours i d a := by
    obtain ⟨u, hu⟩ := i.property
    have f : R.block (if d = 0 then x else y) = R.block x := by split <;> simp [xy]
    obtain ⟨z, hz, c⟩ := R.across _ u.val a (show R.block
      (if d = 0 then x else y) ≠ R.block u.val by rw [f]; exact u.property)
    refine ⟨⟨z, by rw [hz]; exact u.property⟩, Subtype.ext (hz.trans hu), ?_⟩
    rw [unpack]
    split at c <;> simp_all
  across u j h e := by
    obtain ⟨v, hv⟩ := j.property
    have uv : R.block u.val ≠ R.block v.val := fun r => e (Subtype.ext (r.trans hv))
    obtain ⟨z, hz, c⟩ := R.across u.val v.val h uv
    exact ⟨⟨z, by rw [hz]; exact v.property⟩, Subtype.ext (hz.trans hv), c⟩
  witness u d h a t := by
    rw [unpack] at t
    let w := if d = 0 then x else y
    have f : R.block w = R.block x := by unfold w; split <;> simp [xy]
    have g : F (R.col w u.val) h a := by
      unfold w; split <;> split at t <;> first | assumption | contradiction
    obtain ⟨z, wz, uz, c, s⟩ := R.cross w u.val h a (by rw [f]; exact u.property) g
    rw [f] at wz
    refine ⟨⟨z, wz⟩, fun e => uz (congrArg Subtype.val e), c, ?_⟩
    rw [unpack]
    unfold w at s
    split at s <;> simp_all

variable {shift : Bool} (S : Chart X (Encoding.allowed shift))

/-- A specified profile forces its block and any other exterior block to
exhaust the complement of the reference block. -/
def Restriction (b : Hue) : Prop :=
  ∀ x y xy ne {i j k : S.Exterior x}, i ≠ j → i ≠ k → j ≠ k →
    V (S.frame x y xy ne) i (pack 0 b) → False

theorem indices [Nonempty X] {c : Hue} (no : S.Restriction c) :
    ∃ f : X → Hue, Function.Surjective f ∧ ∀ u v, f u = f v ↔ S.block u = S.block v := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, _, xy, _, ne, _⟩ := S.three x
  obtain ⟨u, xu, a, b⟩ := S.internal x y 0 c xy ne
  obtain ⟨v, xv, uv, _, _⟩ := S.cross x u 1 0 xu (by rw [a]; cases shift <;> decide +kernel)
  let F := S.frame x y xy ne
  let i : S.Outside x := ⟨u, xu⟩
  let j : S.Outside x := ⟨v, xv⟩
  have cv : V F (S.place i) (pack 0 c) := by
    refine ⟨i, rfl, ?_⟩
    change pack (S.col x u) (S.col y u) = pack 0 c
    rw [a, b]
  have ex (w : X) (wx : S.block w ≠ S.block x) (wu : S.block w ≠ S.block u) :
      S.block w = S.block v := by
    by_contra wv
    let k : S.Outside x := ⟨w, wx.symm⟩
    apply no x y xy ne (i := S.place i) (j := S.place j) (k := S.place k) _ _ _ cv
    · exact fun e => uv (congrArg Subtype.val e)
    · exact fun e => wu.symm (congrArg Subtype.val e)
    · exact fun e => wv (congrArg Subtype.val e.symm)
  let f (w : X) : Hue :=
    if S.block w = S.block x then 0 else if S.block w = S.block u then 1 else 2
  refine ⟨f, ?_, ?_⟩
  · intro c
    fin_cases c
    · exact ⟨x, by simp [f]⟩
    · exact ⟨u, by simp [f, xu.symm]⟩
    · exact ⟨v, by simp [f, xv.symm, uv.symm]⟩
  · intro s t
    constructor
    · have g (w : X) : S.block w =
          if f w = 0 then S.block x else if f w = 1 then S.block u else S.block v := by
        by_cases a : S.block w = S.block x
        · simp [f, a]
        by_cases b : S.block w = S.block u
        · simp [f, b, xu.symm]
        simpa [f, a, b] using ex w a b
      intro h
      rw [g s, g t, h]
    · intro h
      unfold f; rw [h]

/-- Read the colour clockwise. For 1041 we must also subtract the index
of the starting block to make precisely the rainbow triangles illegal. -/
def offset (s : Bool) (i : Hue) : Hue := if s then i else 0

def rotate (s : Bool) (i j c : Hue) : Hue :=
  if i = j then 0 else if j = i + 1 then c - offset s i else -c - offset s j

def undo (s : Bool) (i j c : Hue) : Hue :=
  if j = i + 1 then c + offset s i else -(c + offset s j)

def twist (s : Bool) (i : Hue) := offset s (i + 1)

theorem third (i j k : Hue) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) : k = -(i+j) :=
  (by decide +kernel : ∀ s t u : Hue, s ≠ t → s ≠ u → t ≠ u → u = -(s+t)) i j k a b c

theorem rainbow (i j k c h a : Hue) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (t : Encoding.allowed shift c h a) :
    rotate shift i j c = rotate shift i k a ∨ rotate shift i j c = rotate shift j k h ∨
      rotate shift i k a = rotate shift j k h := by
  rw [third i j k ij ik jk]
  exact (by cases shift <;> decide +kernel : ∀ i j c h a : Hue, i ≠ j →
    Encoding.allowed shift c h a →
    rotate shift i j c = rotate shift i (-(i+j)) a ∨
    rotate shift i j c = rotate shift j (-(i+j)) h ∨
    rotate shift i (-(i+j)) a = rotate shift j (-(i+j)) h) i j c h a ij t

theorem rotate_undo (shift : Bool) (i j a : Hue) (e : i ≠ j) :
    rotate shift i j (undo shift i j a) = a :=
  (by cases shift <;> decide +kernel : ∀ s t c : Hue, s ≠ t →
    rotate shift s t (undo shift s t c) = c) i j a e

theorem from_chart [Nonempty X] {c : Hue} (no : S.Restriction c) :
    Nonempty (Three (twist shift) X) := by
  obtain ⟨f, onto, eq⟩ := S.indices no
  have apart' (u v : X) : f u ≠ f v ↔ S.block u ≠ S.block v := not_congr (eq u v)
  refine ⟨⟨f, fun x y => rotate shift (f x) (f y) (S.col x y), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x y
    by_cases h : f x = f y
    · simp [rotate, h]
    rw [S.reverse x y ((apart' x y).mp h)]
    exact (by cases shift <;> decide +kernel : ∀ i j c : Hue,
      rotate shift i j c = rotate shift j i (-c)) _ _ _
  · intro i
    obtain ⟨x, rfl⟩ := onto i
    obtain ⟨y, z, a, b, ne⟩ := S.three x
    exact ⟨x, y, z, rfl, (eq y x).mpr a.symm, (eq z x).mpr b.symm, ne⟩
  · intro x y z xy xz yz
    exact rainbow _ _ _ _ _ _ xy xz yz
      (S.legal _ _ _ ((apart' _ _).mp xy) ((apart' _ _).mp xz) ((apart' _ _).mp yz))
  · intro x y a b xy t
    let k := -(f x + f y)
    have s : Encoding.allowed shift (S.col x y) (undo shift (f y) k b) (undo shift (f x) k a) :=
      (by cases shift <;> decide +kernel : ∀ i j a b c : Hue, i ≠ j →
        (a = b ∨ a = rotate shift i j c ∨ b = rotate shift i j c) →
        Encoding.allowed shift c (undo shift j (-(i+j)) b) (undo shift i (-(i+j)) a)) _ _ _ _ _ xy t
    obtain ⟨z, xz, yz, h, l⟩ := S.cross x y _ _ ((apart' _ _).mp xy) s
    have m := (apart' _ _).mpr xz
    have n := (apart' _ _).mpr yz
    have e : f z = k := third _ _ _ xy m n
    refine ⟨z, m.symm, n.symm, ?_, ?_⟩
    · rw [l, ← e]; exact rotate_undo shift _ _ _ m
    · rw [h, ← e]; exact rotate_undo shift _ _ _ n
  · intro x y a b xy ne
    obtain ⟨z, xz, c, d⟩ :=
      S.internal x y (a + offset shift (f x)) (b + offset shift (f x)) ((eq x y).mp xy) ne
    have m := (apart' _ _).mpr xz
    have plus : ∀ i c : Hue, rotate shift i (i+1) (c + offset shift i) = c := by
      cases shift <;> decide +kernel
    have minus : ∀ i c : Hue, rotate shift i (i+2) (c + offset shift i) = twist shift i - c := by
      cases shift <;> decide +kernel
    rcases (by decide +kernel : ∀ i j : Hue, i ≠ j → j = i+1 ∨ j = i+2) _ _ m with e | e
    · left
      exact ⟨z, e, by rw [c, e, plus], by rw [d, ← xy, e, plus]⟩
    · right
      exact ⟨z, e, by rw [c, e, minus], by rw [d, ← xy, e, minus]⟩

end RACatalog.S2N1.Blocks.Chart
