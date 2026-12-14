/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.CycleCode
public import Solution.Theory.Blocks.Frame
import Mathlib.Tactic.FinCases

@[expose] public section

namespace RACatalog.S2N1.Blocks

/-- A three-block rainbow-free chart. The hue of each cross edge is read in the
clockwise direction, regardless of the order of the two arguments to `E`. -/
structure Three (d : Fin 3 → Fin 3) (V : Type) where
  block : V → Fin 3
  E : V → V → Fin 3
  symm : ∀ x y, E x y = E y x
  three : ∀ i, ∃ x y z, block x = i ∧ block y = i ∧ block z = i ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z
  legal : ∀ x y z, block x ≠ block y → block x ≠ block z → block y ≠ block z →
    E x y = E x z ∨ E x y = E y z ∨ E x z = E y z
  cross : ∀ x y (a b : Fin 3), block x ≠ block y →
    (a = b ∨ a = E x y ∨ b = E x y) →
    ∃ z, block z ≠ block x ∧ block z ≠ block y ∧ E x z = a ∧ E y z = b
  internal : ∀ x y (a b : Fin 3), block x = block y → x ≠ y →
    (∃ z, block z = block x + 1 ∧ E x z = a ∧ E y z = b) ∨
    (∃ z, block z = block x + 2 ∧ E x z = d (block x) - a ∧ E y z = d (block x) - b)

namespace Three

open Many (Alts offer skip positive)

abbrev H := Fin 3
abbrev U := Fin 18
abbrev D := Fin 2

def ok (a b c : H) : Bool := a == b || (a == c || b == c)

/-- Profile number 9s + 3a + b denotes a point in block s+1 seeing
the two anchors in block 0 in colours a and b respectively. -/
def side (u : U) : H := if u.val < 9 then 1 else 2
def hue (u : U) (i : D) : H :=
  if i = 0 then ⟨u.val / 3 % 3, by omega⟩ else ⟨u.val % 3, by omega⟩

def pack (s a b : H) : U :=
  ⟨(if s = 1 then 0 else 9) + 3 * a.val + b.val, by split <;> omega⟩

theorem side_ne : ∀ u, side u ≠ 0 := by decide
theorem side_pack : ∀ s a b, s ≠ 0 → side (pack s a b) = s := by decide
theorem hue_pack : ∀ s a b i, hue (pack s a b) i = if i = 0 then a else b := by decide
theorem profile_eq : ∀ u v, side u = side v → (∀ i, hue u i = hue v i) → u = v := by
  intro u v s hh
  have f : ∀ w, pack (side w) (hue w 0) (hue w 1) = w := by decide
  exact (f u).symm.trans (by rw [s, hh, hh, f])

def link (u v : U) (h : H) : Bool :=
  side u != side v && ok (hue u 0) (hue v 0) h && ok (hue u 1) (hue v 1) h

/-- The part of the chart used to show that all profiles occur.
Only the internal demands of block zero are needed in this argument.
We have shifted all hues so the twist in that block is zero. -/
structure Frame (V : Type) where
  B : V → H
  E : V → V → H
  symm : ∀ x y, E x y = E y x
  three : ∀ i, ∃ x y z, B x = i ∧ B y = i ∧ B z = i ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z
  legal : ∀ x y z, B x ≠ B y → B x ≠ B z → B y ≠ B z → ok (E x y) (E x z) (E y z)
  cross : ∀ x y (a b : H), B x ≠ B y → ok a b (E x y) →
    ∃ z, B z ≠ B x ∧ B z ≠ B y ∧ E x z = a ∧ E y z = b
  cover : ∀ x y (a b : H), B x = 0 → B y = 0 → x ≠ y →
    (∃ z, B z = 1 ∧ E x z = a ∧ E y z = b) ∨
    (∃ z, B z = 2 ∧ E x z = -a ∧ E y z = -b)

variable {V : Type} {d : H → H}

def shift (R : Three d V) (i : H) : Frame V where
  B x := R.block x - i
  E x y := R.E x y + d i
  symm x y := by rw [R.symm]
  three j := by
    obtain ⟨x, y, z, hx, hy, hz, h⟩ := R.three (j + i)
    exact ⟨x, y, z, by simp [hx], by simp [hy], by simp [hz], h⟩
  legal x y z xy xz yz := by
    simp only [ne_eq, sub_left_inj] at xy xz yz
    simpa [ok] using R.legal x y z xy xz yz
  cross x y a b xy h := by
    simp only [ne_eq, sub_left_inj] at xy
    obtain ⟨z, zx, zy, a', b'⟩ := R.cross x y (a - d i) (b - d i) xy (by
      simpa [ok, sub_eq_iff_eq_add] using h)
    exact ⟨z, by simpa, by simpa, by simp [a'], by simp [b']⟩
  cover x y a b hx hy ne := by
    replace hx := sub_eq_zero.mp hx
    replace hy := sub_eq_zero.mp hy
    rcases R.internal x y (a - d i) (b - d i) (hx.trans hy.symm) ne with
      ⟨z, h, u, v⟩ | ⟨z, h, u, v⟩
    · exact .inl ⟨z, by simp [h, hx], by simp [u], by simp [v]⟩
    · have f : ∀ a b : H, b - (a - b) + b = -a := by decide
      exact .inr ⟨z, by simp [h, hx], by rw [u, hx, f], by rw [v, hx, f]⟩

structure Pair (V : Type) extends Frame V where
  x : D → V
  base : ∀ i, B (x i) = 0
  diff : x 0 ≠ x 1

variable (M : Pair V)

def profile (y : V) : U := pack (M.B y) (M.E (M.x 0) y) (M.E (M.x 1) y)

theorem level {y : V} (h : M.B y ≠ 0) : side (profile M y) = M.B y := side_pack _ _ _ h
theorem tone (y : V) (i : D) : hue (profile M y) i = M.E (M.x i) y := by
  rw [profile, hue_pack]
  fin_cases i <;> rfl

theorem valid {y z : V} (hy : M.B y ≠ 0) (hz : M.B z ≠ 0) (ne : M.B y ≠ M.B z) :
    link (profile M y) (profile M z) (M.E y z) := by
  have t (i : D) := M.legal (M.x i) y z (by rw [M.base]; exact Ne.symm hy)
    (by rw [M.base]; exact Ne.symm hz) ne
  simp [link, level M hy, level M hz, ne, tone, t]

structure Occ (u : U) : Prop where
  exists_point : ∃ y, M.B y ≠ 0 ∧ profile M y = u

structure Edge (u v : U) (h : H) : Prop where
  exists_edge : ∃ y z, M.B y ≠ 0 ∧ M.B z ≠ 0 ∧ profile M y = u ∧ profile M z = v ∧ M.E y z = h

theorem left (u v : U) (h : H) : Edge M u v h → (¬ Occ M u) → False := by
  rintro ⟨y, z, hy, _, p, _⟩ no
  exact no ⟨y, hy, p⟩

theorem reverse (u v : U) (h : H) : Edge M u v h → (¬ Edge M v u h) → False := by
  rintro ⟨y, z, hy, hz, p, q, r⟩ no
  exact no ⟨z, y, hz, hy, q, p, (M.symm z y).trans r⟩

theorem meet (u v : U) (ne : side u ≠ side v) :
    Occ M u → Occ M v → Alts ((List.finRange 3).filter (link u v)) (Edge M u v) := by
  rintro ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
  rw [level M hy, level M hz] at ne
  exact offer (x := M.E y z) (by simp [valid M hy hz ne]) ⟨y, z, hy, hz, rfl, rfl, rfl⟩

theorem across (u : U) (i : D) (a b : H) (h : ok a b (hue u i)) :
    Occ M u → Alts ((List.finRange 18).filter fun v => link u v b && hue v i == a)
      (fun v => Edge M u v b) := by
  rintro ⟨y, hy, rfl⟩
  rw [tone] at h
  obtain ⟨z, hz, n, p, q⟩ := M.cross (M.x i) y a b (by rw [M.base]; exact Ne.symm hy) h
  rw [M.base] at hz
  have l := valid M hy hz (Ne.symm n)
  rw [q] at l
  exact offer (x := profile M z) (by simp [tone, l, p]) ⟨y, z, hy, hz, rfl, rfl, q⟩

theorem onto (s : H) (i : D) (a : H) (sn : s ≠ 0) :
    Alts ((List.finRange 18).filter fun u => side u == s && hue u i == a) (Occ M) := by
  obtain ⟨y, _, _, hy, _⟩ := M.three (-s)
  obtain ⟨z, n, t, p, _⟩ := M.cross (M.x i) y a a
    (by rw [M.base, hy]; simpa [eq_comm]) (by simp [ok])
  rw [M.base] at n
  rw [hy] at t
  have f : ∀ s t : H, s ≠ 0 → t ≠ 0 → t ≠ -s → t = s := by decide
  exact offer (x := profile M z) (by simp [tone, level M n, p, f _ _ sn n t]) ⟨z, n, rfl⟩

theorem cover (a b : H) :
    (¬ Occ M (pack 1 a b)) → (¬ Occ M (pack 2 (-a) (-b))) → False := by
  intro h k
  rcases M.cover _ _ a b (M.base 0) (M.base 1) M.diff with ⟨z, u, v, w⟩ | ⟨z, u, v, w⟩
  · exact h ⟨z, by simp [u], by simp [profile, u, v, w]⟩
  · exact k ⟨z, by simp [u], by simp [profile, u, v, w]⟩

/-- Adjoin a third anchor, which need not have been chosen in advance. -/
structure Third where
  z : V
  base : M.B z = 0
  fresh : ∀ i, z ≠ M.x i

theorem plenty : Nonempty (Third M) := by
  obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := M.three 0
  have f : (x ≠ M.x 0 ∧ x ≠ M.x 1) ∨ (y ≠ M.x 0 ∧ y ≠ M.x 1) ∨
      (z ≠ M.x 0 ∧ z ≠ M.x 1) := by grind
  have g (w : V) (hw : M.B w = 0) (n : w ≠ M.x 0 ∧ w ≠ M.x 1) : Nonempty (Third M) :=
    ⟨w, hw, by intro i; fin_cases i <;> first | exact n.1 | exact n.2⟩
  exact f.elim (g _ hx) (fun t => t.elim (g _ hy) (g _ hz))

noncomputable def extra := Classical.choice (plenty M)

variable {M} (T : Third M)

/-- Refine a profile by one more hue. -/
structure Seen (u : U) (a : H) : Prop where
  exists_point : ∃ y, M.B y ≠ 0 ∧ profile M y = u ∧ M.E T.z y = a

variable (M) in
noncomputable def probe (u v : U) (a b : H) : Third M := by
  classical
  exact if h : ∃ T : Third M, Seen T u a ∧ Seen T v b then h.choose else extra M

def newRow (u v : U) (a b : H) : Bool :=
  !((hue u 0 == a && hue v 0 == b) || (hue u 1 == a && hue v 1 == b))

variable (M) in
theorem realize (u v : U) (a b h : H) (n : side u ≠ side v) (k : ok a b h)
    (f : newRow u v a b) (e : Edge M u v h) :
    Seen (probe M u v a b) u a ∧ Seen (probe M u v a b) v b := by
  have existsRow : ∃ T : Third M, Seen T u a ∧ Seen T v b := by
    obtain ⟨y, z, hy, hz, rfl, rfl, rfl⟩ := e.exists_edge
    rw [level M hy, level M hz] at n
    obtain ⟨w, m, p, q, r⟩ := M.cross y z a b n k
    have aux : ∀ i j k : H, i ≠ 0 → j ≠ 0 → i ≠ j → k ≠ i → k ≠ j → k = 0 := by decide
    have hw := aux _ _ _ hy hz n m p
    rw [M.symm] at q r
    have fresh : ∀ i, w ≠ M.x i := by
      intro i eq
      subst w
      simp only [newRow, Fin.isValue, tone, Bool.not_or, Bool.not_and, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq] at f
      fin_cases i
      · exact f.1.elim (fun n => n q) (fun n => n r)
      · exact f.2.elim (fun n => n q) (fun n => n r)
    exact ⟨⟨w, hw, fresh⟩, ⟨y, hy, rfl, q⟩, ⟨z, hz, rfl, r⟩⟩
  rw [probe, dite_eq_left existsRow]
  exact existsRow.choose_spec

variable (M) in
theorem needL (u v : U) (a b h : H) (n : side u ≠ side v) (k : ok a b h)
    (f : newRow u v a b) :
    Edge M u v h → (¬ Seen (probe M u v a b) u a) → False :=
  fun e => positive (realize M u v a b h n k f e).1

variable (M) in
theorem needR (u v : U) (a b h : H) (n : side u ≠ side v) (k : ok a b h)
    (f : newRow u v a b) :
    Edge M u v h → (¬ Seen (probe M u v a b) v b) → False :=
  fun e => positive (realize M u v a b h n k f e).2

theorem back (u : U) (a : H) : Seen T u a → (¬ Occ M u) → False := by
  rintro ⟨y, hy, p, _⟩ no
  exact no ⟨y, hy, p⟩

theorem refinePoint (u : U) : Occ M u → Alts (List.finRange 3) (Seen T u) := by
  rintro ⟨y, hy, rfl⟩
  exact offer (x := M.E T.z y) (by simp) ⟨y, hy, rfl, rfl⟩

def coord (u : U) (a i : H) : H := if i = 2 then a else hue u ⟨i.val % 2, by omega⟩
def anchor (i : H) : V := if i = 2 then T.z else M.x ⟨i.val % 2, by omega⟩

theorem reading (i : H) (y : V) :
    coord (profile M y) (M.E T.z y) i = M.E (anchor T i) y := by
  unfold coord anchor
  split <;> simp [tone]

def all : List (U × H) := (List.finRange 18).product (List.finRange 3)

theorem request (u : U) (c i a b : H) (k : ok a b (coord u c i)) :
    Seen T u c →
      Alts (all.filter fun v => link u v.1 b && ok c v.2 b && coord v.1 v.2 i == a)
        (fun v => Seen T v.1 v.2) := by
  rintro ⟨y, hy, rfl, rfl⟩
  rw [reading] at k
  have base : M.B (anchor T i) = 0 := by
    unfold anchor; split <;> first | exact T.base | exact M.base _
  obtain ⟨z, hz, n, p, q⟩ := M.cross _ y a b (by rw [base]; exact Ne.symm hy) k
  rw [base] at hz
  have l := valid M hy hz (Ne.symm n)
  have o := M.legal T.z y z (by rw [T.base]; exact Ne.symm hy)
    (by rw [T.base]; exact Ne.symm hz) (Ne.symm n)
  rw [q] at l o
  exact offer (x := (profile M z, M.E T.z z)) (by simp [all, l, o, reading, p]) ⟨z, hz, rfl, rfl⟩

theorem clash (u v : U) (a b : H) (n : side u ≠ side v)
    (bad : (List.finRange 3).all fun h => !(link u v h && ok a b h)) :
    Seen T u a → Seen T v b → False := by
  rintro ⟨y, hy, rfl, rfl⟩ ⟨z, hz, rfl, rfl⟩
  rw [level M hy, level M hz] at n
  have k := M.legal T.z y z (by rw [T.base]; exact Ne.symm hy)
    (by rw [T.base]; exact Ne.symm hz) n
  have q := List.all_eq_true.mp bad (M.E y z) (by simp)
  simp [valid M hy hz n, k] at q

/-- Restricting to either old anchor and the new one gives another pair. -/
def subpair (i : D) : Pair V where
  toFrame := M.toFrame
  x j := if j = 0 then M.x i else T.z
  base j := by split <;> first | exact M.base _ | exact T.base
  diff := Ne.symm (T.fresh i)

def fiber (i : D) (u : U) :=
  (List.finRange 18).filter fun v => side v == side u && hue v i == hue u 0

theorem project (i : D) (u : U) {tail : Prop} (h : Occ (subpair T i) u) :
    Alts (fiber i u) (fun v => Seen T v (hue u 1)) tail := by
  obtain ⟨y, hy, rfl⟩ := h.exists_point
  have p := level (subpair T i) hy
  refine offer (x := profile M y) ?_ ⟨y, hy, rfl, ?_⟩
  · simp only [fiber, p, Fin.isValue, tone, List.mem_filter, List.mem_finRange, level M hy,
      Bool.and_eq_true, beq_iff_eq, true_and]
    exact ⟨rfl, rfl⟩
  · rw [tone]; rfl

abbrev Rule (V : Type) (u v : U) :=
  ∀ M : Pair V, (¬ Occ M u) → (¬ Occ M v) → False

theorem liftRule (i : D) {u v : U} (h : Rule V u v) :
    Alts (fiber i u) (fun w => Seen T w (hue u 1))
      (Alts (fiber i v) (fun w => Seen T w (hue v 1))) := by
  classical
  by_cases hu : Occ (subpair T i) u
  · exact project T i u hu
  · exact skip _ _ (project T i v (Classical.byContradiction (h _ hu)))

theorem single {u : U} (h : Rule V u u) (M : Pair V) : (¬ Occ M u) → False :=
  fun no => h M no no

theorem liftOne (i : D) {u : U} (h : Rule V u u) :
    Alts (fiber i u) (fun w => Seen T w (hue u 1)) :=
  project T i u (Classical.byContradiction (single h _))

/-- Exchange the anchors, negate all hues, or exchange the outside blocks.
All three changes preserve the hypotheses for block zero. -/
def sign (b : Bool) (a : H) : H := if b then -a else a
def perm (b : Bool) (i : D) : D := if b then 1 - i else i

@[simp] theorem cancel (b : Bool) (a : H) : sign b (sign b a) = a := by cases b <;> simp [sign]
@[simp] theorem fix (b : Bool) : sign b 0 = 0 := by cases b <;> simp [sign]
@[simp] theorem commute (b : Bool) (a : H) : sign b (-a) = - sign b a := by cases b <;> rfl
@[simp] theorem reflect (b : Bool) (a c : H) : sign b a = sign b c ↔ a = c :=
  ⟨fun h => by simpa using congrArg (sign b) h, fun h => h ▸ rfl⟩
@[simp] theorem zero (b : Bool) (a : H) : sign b a = 0 ↔ a = 0 :=
  ⟨fun h => by simpa using congrArg (sign b) h, fun h => h ▸ fix b⟩
@[simp] theorem undo : ∀ b i, perm b (perm b i) = i := by decide

def relabel (M : Pair V) (r s t : Bool) : Pair V where
  x i := M.x (perm r i)
  B y := sign t (M.B y)
  E x y := sign s (M.E x y)
  symm x y := by rw [M.symm]
  base i := by simp [M.base]
  diff := by cases r <;> first | exact M.diff | exact Ne.symm M.diff
  three i := by
    obtain ⟨x, y, z, hx, hy, hz, h⟩ := M.three (sign t i)
    exact ⟨x, y, z, by simp [hx], by simp [hy], by simp [hz], h⟩
  legal x y z xy xz yz := by
    simp only [ne_eq, reflect] at xy xz yz
    simpa [ok] using M.legal x y z xy xz yz
  cross x y a b xy k := by
    have keep (a b c : H) (e : ok a b c) : ok (sign s a) (sign s b) (sign s c) := by
      simpa [ok] using e
    obtain ⟨z, hx, hy, p, q⟩ := M.cross x y (sign s a) (sign s b) (by simpa using xy)
      (by simpa using keep _ _ _ k)
    exact ⟨z, by simpa, by simpa, by simp [p], by simp [q]⟩
  cover x y a b hx hy ne := by
    have k := M.cover x y (sign t (sign s a)) (sign t (sign s b))
      (by simpa using hx) (by simpa using hy) ne
    cases t
    · rcases k with ⟨z, u, v, w⟩ | ⟨z, u, v, w⟩
      · exact .inl ⟨z, u, by rw [v]; exact cancel s a, by rw [w]; exact cancel s b⟩
      · exact .inr ⟨z, u, by rw [v, commute]; exact congrArg Neg.neg (cancel s a),
          by rw [w, commute]; exact congrArg Neg.neg (cancel s b)⟩
    · rcases k with ⟨z, u, v, w⟩ | ⟨z, u, v, w⟩
      · exact .inr ⟨z, by rw [u]; rfl, by rw [v]; change sign s (-sign s a) = _; simp,
          by rw [w]; change sign s (-sign s b) = _; simp⟩
      · exact .inl ⟨z, by rw [u]; rfl, by rw [v]; change sign s (- -sign s a) = _; simp,
          by rw [w]; change sign s (- -sign s b) = _; simp⟩

def reindex (r s t : Bool) (u : U) : U :=
  pack (sign t (side u)) (sign s (hue u (perm r 0))) (sign s (hue u (perm r 1)))

theorem original (r s t : Bool) (u : U) (h : Occ (relabel M r s t) u) :
    Occ M (reindex r s t u) := by
  obtain ⟨y, hy, rfl⟩ := h.exists_point
  refine ⟨y, by simpa [relabel] using hy, ?_⟩
  rw [reindex, level _ hy, tone, tone]
  simp [relabel, profile]

theorem rename (r s t : Bool) {u v : U} (h : Rule V u v) :
    Rule V (reindex r s t u) (reindex r s t v) := by
  intro M a b
  exact h (relabel M r s t) (fun p => a (original _ _ _ _ p)) (fun p => b (original _ _ _ _ p))

def anchors (F : Frame V) (x y : V) (hx : F.B x = 0) (hy : F.B y = 0) (n : x ≠ y) :
    Pair V where
  toFrame := F
  x i := if i = 0 then x else y
  base i := by split <;> first | exact hx | exact hy
  diff := n

def Full (V : Type) : Prop := ∀ (M : Pair V) u, Occ M u
def Complete (M : Pair V) : Prop := ∀ y z a b, M.B y ≠ 0 → M.B y = M.B z → y ≠ z →
  ∃ w, M.B w ≠ 0 ∧ M.B w ≠ M.B y ∧ M.E y w = a ∧ M.E z w = b

theorem complete (full : Full V) (R : Three d V) {x y : V}
    {hx : (shift R 0).B x = 0} {hy : (shift R 0).B y = 0} {n : x ≠ y} :
    Complete (anchors (shift R 0) x y hx hy n) := by
  intro j k a b h eq ne
  change R.block j - 0 ≠ 0 at h
  change R.block j - 0 = R.block k - 0 at eq
  rw [sub_zero] at h
  simp only [sub_zero] at eq
  let c := R.block j
  let N := anchors (shift R c) j k (by change c - c = 0; simp)
    (by change R.block k - c = 0; rw [← eq]; exact sub_self _) ne
  obtain ⟨w, hw, u⟩ := (full N (pack c (a - d 0 + d c) (b - d 0 + d c))).exists_point
  have b0 := level N hw
  have p := tone N w 0
  have q := tone N w 1
  rw [u, side_pack _ _ _ h] at b0
  rw [u, hue_pack] at p q
  change c = R.block w - c at b0
  change a - d 0 + d c = R.E j w + d c at p
  change b - d 0 + d c = R.E k w + d c at q
  have f : ∀ c t : H, c ≠ 0 → c = t - c → t ≠ 0 ∧ t ≠ c := by decide
  obtain ⟨t, v⟩ := f _ _ h b0
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · change R.block w - 0 ≠ 0
    simpa
  · change R.block w - 0 ≠ c - 0
    simpa
  · exact (sub_eq_iff_eq_add.mp (add_right_cancel p)).symm
  · exact (sub_eq_iff_eq_add.mp (add_right_cancel q)).symm

theorem joint (comp : Complete M) (u v : U) (a b l r : H)
    (s : side u = side v) (n : (u, a) ≠ (v, b)) :
    Seen T u a → Seen T v b →
      Alts (all.filter fun w => link u w.1 l && link v w.1 r && ok a w.2 l && ok b w.2 r)
        (fun w => Seen T w.1 w.2) := by
  rintro ⟨y, hy, rfl, rfl⟩ ⟨z, hz, rfl, rfl⟩
  rw [level M hy, level M hz] at s
  obtain ⟨w, hw, d, p, q⟩ := comp y z l r hy s (by rintro rfl; exact n rfl)
  have dj : M.B z ≠ M.B w := by rw [← s]; exact Ne.symm d
  have p' := valid M hy hw (Ne.symm d)
  have q' := valid M hz hw dj
  have a' := M.legal T.z y w (by rwa [T.base, ne_comm]) (by rwa [T.base, ne_comm]) (Ne.symm d)
  have b' := M.legal T.z z w (by rwa [T.base, ne_comm]) (by rwa [T.base, ne_comm]) dj
  rw [p] at p' a'
  rw [q] at q' b'
  exact offer (x := (profile M w, M.E T.z w)) (by simp [all, p', q', a', b']) ⟨w, hw, rfl, rfl⟩

end Three
end RACatalog.S2N1.Blocks
