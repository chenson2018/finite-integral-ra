/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Patches

/-!
# Marked ultrametric spaces

The atoms of the structures in this file play four *roles*: `1` and `2` are the two halves of
one *hue*, `2` being the *marked* half, and `3` and `4` are two more hues. A triangle of diversity
atoms is allowed when its three hues are not all different, and, when two of its edges are
marked, its third edge is not marked if `triangle` holds and is not `4` if `wedge` holds
(`MarkedUltrametric.Legal`).

The representation is built from finite ultrametric spaces: the hue of a pair is a function of
the distance between its points (`MarkedUltrametric.Space`), so that no triangle has three
different hues, and some edges of the hue `1` are marked. A cycle on a pair `(x, y)` gets a new
witness `z` (`MarkedUltrametric.fill`):

* if the two atoms of the cycle have the same hue, `z` is placed far from all points, at a new
  distance larger than all others, painted with that hue;
* otherwise `z` is placed just below the distance of `x` and `y`, at a new distance painted with
  the hue of the edge from `x` to `z`, so that the edge to `y` keeps its old hue; a cycle `(4, 2)`
  on a marked edge is instead witnessed right next to `x`, if `wedge` holds.

All distances are doubled at every step, so the new distance is odd and differs from all old
ones. Only the edges from `z` to `x` and `y` may be marked, so a triangle with two marked edges
through `z` is a triangle on the pair `(x, y)`, which the cycle allows, or one with the marked
edge from `x` or `y` to a third point `w`; the placement of `z` keeps the edge from `z` to `w`
off the hue `4` then.

An algebra whose atoms have these roles (`CycleCode.IsMarkedUltrametric`: the roles are a
permutation of its atoms) is representable (`IntegralAtom.representable_of_markedUltrametric`).
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace MarkedUltrametric

/-- The hue of a role: the marked half `2` belongs to the hue `1`. -/
def fuse (a : ℕ) : ℕ := if a = 2 then 1 else a

theorem fuse_fuse (a : ℕ) : fuse (fuse a) = fuse a := by
  unfold fuse
  split_ifs <;> omega

theorem fuse_ne_two (a : ℕ) : fuse a ≠ 2 := by
  unfold fuse
  split_ifs <;> omega

theorem fuse_eq_zero (a : ℕ) : fuse a = 0 ↔ a = 0 := by
  simp only [fuse]
  split <;> omega

theorem fuse_eq_four (a : ℕ) : fuse a = 4 ↔ a = 4 := by
  simp only [fuse]
  split <;> omega

theorem fuse_lt {a : ℕ} (h : a < 5) : fuse a < 5 := by
  unfold fuse
  split_ifs <;> omega

variable (triangle wedge : Bool)

/-- The condition on a triangle with two marked edges `a` and `b` and the third edge `c`. -/
def Wedge (a b c : ℕ) : Prop :=
  a = 2 → b = 2 → (wedge = true → c ≠ 4) ∧ (triangle = true → c ≠ 2)

/-- The triangles of roles that are allowed. -/
def Legal (a b c : ℕ) : Prop :=
  (a = 0 → b = c) ∧ (b = 0 → a = c) ∧ (c = 0 → a = b) ∧
  (fuse a = fuse b ∨ fuse a = fuse c ∨ fuse b = fuse c) ∧
  Wedge triangle wedge a b c ∧ Wedge triangle wedge a c b ∧ Wedge triangle wedge b c a

set_option synthInstance.maxSize 4096 in
instance (a b c : ℕ) : Decidable (Legal triangle wedge a b c) := by
  unfold Legal Wedge
  infer_instance

variable {triangle wedge}

theorem Legal.swap {a b c : ℕ} (g : Legal triangle wedge a b c) : Legal triangle wedge b a c := by
  obtain ⟨ha, hb, hc, rain, w, wa, wb⟩ := g
  refine ⟨hb, ha, fun e => (hc e).symm, ?_, fun ea eb => w eb ea, wb, wa⟩
  rcases rain with e | e | e
  · exact .inl e.symm
  · exact .inr (.inr e)
  · exact .inr (.inl e)

/-- A finite ultrametric space with labels: the hue of a pair is the `paint` of its distance,
and the marked edges obey the conditions of `Legal`. -/
structure Space (triangle wedge : Bool) (X : Type) where
  /-- The distance. -/
  d : X → X → ℕ
  /-- A bound on the distances. -/
  bound : ℕ
  le_bound (u v : X) : d u v ≤ bound
  symm (u v : X) : d u v = d v u
  d_eq_zero (u v : X) : d u v = 0 ↔ u = v
  ultra (u v w : X) : d u v ≤ max (d u w) (d v w)
  /-- The label of a pair, a role. -/
  lab : X → X → ℕ
  /-- The hue of a distance. -/
  paint : ℕ → ℕ
  paint_zero : paint 0 = 0
  hue (u v : X) : fuse (lab u v) = paint (d u v)
  lab_lt (u v : X) : lab u v < 5
  lab_symm (u v : X) : lab u v = lab v u
  lab_eq_zero (u v : X) : lab u v = 0 ↔ u = v
  marked (u v w : X) : lab u v = 2 → lab v w = 2 →
    (wedge = true → lab u w ≠ 4) ∧ (triangle = true → lab u w ≠ 2)

namespace Space

variable {X : Type} (H : Space triangle wedge X)

theorem lab_self (u : X) : H.lab u u = 0 := (H.lab_eq_zero u u).2 rfl

theorem d_self (u : X) : H.d u u = 0 := (H.d_eq_zero u u).2 rfl

theorem legal (x z y : X) : Legal triangle wedge (H.lab x z) (H.lab z y) (H.lab x y) := by
  refine ⟨?_, ?_, ?_, ?_, H.marked x z y, ?_, ?_⟩
  · intro e
    rw [(H.lab_eq_zero x z).1 e]
  · intro e
    rw [(H.lab_eq_zero z y).1 e]
  · intro e
    rw [(H.lab_eq_zero x y).1 e, H.lab_symm y z]
  · simp only [H.hue]
    have h₁ := H.ultra x z y
    have h₂ := H.ultra z y x
    have h₃ := H.ultra x y z
    rw [H.symm z x, H.symm y x] at h₂
    rw [H.symm y z] at h₃
    have e : H.d x z = H.d z y ∨ H.d x z = H.d x y ∨ H.d z y = H.d x y := by omega
    exact e.imp (congrArg H.paint) fun h => h.imp (congrArg H.paint) (congrArg H.paint)
  · intro a b
    exact H.marked z x y ((H.lab_symm z x).trans a) b
  · intro a b
    rw [H.lab_symm x z]
    exact H.marked z y x a ((H.lab_symm y x).trans b)

/-- The space and a new point. -/
def addRow {X : Type} (old : X → X → ℕ) (row : X → ℕ) : Option X → Option X → ℕ
  | some u, some v => old u v
  | some u, none => row u
  | none, some v => row v
  | none, none => 0

/-- The hue from a new point at the distance `h` from `x` to the point `w`: the new hue `f` if
`w` is closer to `x` than `h`, and otherwise the hue of `x` and `w`. -/
def tone (x : X) (h f : ℕ) (w : X) : ℕ := if 2 * H.d x w < h then f else fuse (H.lab x w)

/-- The space with a new point at the odd distance `h` from `x`, painted `f`, and the labels
`row` from the new point. -/
def insert (x : X) (h f : ℕ) (hp : 0 < h) (odd : h % 2 = 1) (row : X → ℕ)
    (rh : ∀ w, fuse (row w) = H.tone x h f w) (rp : ∀ w, row w ≠ 0) (rb : ∀ w, row w < 5)
    (twice : ∀ u v, row u = 2 → row v = 2 →
      (wedge = true → H.lab u v ≠ 4) ∧ (triangle = true → H.lab u v ≠ 2))
    (once : ∀ u v, row u = 2 → H.lab u v = 2 → wedge = true → row v ≠ 4) :
    Space triangle wedge (Option X) where
  d := addRow (fun u v => 2 * H.d u v) (fun w => max h (2 * H.d x w))
  bound := max h (2 * H.bound)
  le_bound u v := by
    cases u <;> cases v <;> simp only [addRow]
    · omega
    · rename_i v
      have := H.le_bound x v
      omega
    · rename_i u
      have := H.le_bound x u
      omega
    · rename_i u v
      have := H.le_bound u v
      omega
  symm u v := by cases u <;> cases v <;> simp [addRow, H.symm]
  d_eq_zero u v := by cases u <;> cases v <;> simp [addRow, H.d_eq_zero] <;> omega
  ultra u v w := by
    cases u <;> cases v <;> cases w <;> simp only [addRow]
    · omega
    · omega
    · omega
    · rename_i v w
      have := H.ultra x v w
      omega
    · omega
    · rename_i u w
      have := H.ultra x u w
      omega
    · rename_i u v
      have := H.ultra u v x
      rw [H.symm u x, H.symm v x] at this
      omega
    · rename_i u v w
      have := H.ultra u v w
      omega
  lab := addRow H.lab row
  paint t := if t = h then f else H.paint (t / 2)
  paint_zero := by simp [show 0 ≠ h by omega, H.paint_zero]
  hue u v := by
    have even (t : ℕ) : 2 * t ≠ h := by omega
    have hr (w : X) : fuse (row w) =
        (if max h (2 * H.d x w) = h then f else H.paint (max h (2 * H.d x w) / 2)) := by
      rw [rh]
      unfold tone
      split
      next => simp [max_eq_left (by omega : 2 * H.d x w ≤ h)]
      next =>
        simp [max_eq_right (by omega : h ≤ 2 * H.d x w), even (H.d x w), H.hue]
    cases u <;> cases v <;> simp only [addRow]
    · simp [show 0 ≠ h by omega, H.paint_zero, fuse]
    · apply hr
    · apply hr
    · simp [even, H.hue]
  lab_lt u v := by cases u <;> cases v <;> simp [addRow, H.lab_lt, rb]
  lab_symm u v := by cases u <;> cases v <;> simp [addRow, H.lab_symm]
  lab_eq_zero u v := by cases u <;> cases v <;> simp [addRow, H.lab_eq_zero, rp]
  marked u v w := by
    cases u <;> cases v <;> cases w <;> simp only [addRow]
    all_goals try solve | simp | exact twice _ _ | exact H.marked _ _ _
    · rename_i v w
      intro r e
      exact ⟨once v w r e, fun b rw => (twice v w r rw).2 b e⟩
    · rename_i u v
      intro e r
      rw [H.lab_symm u v] at e
      exact ⟨once v u r e, fun b ru => (twice v u r ru).2 b e⟩

/-- The space with a new point, which keeps the labels of the old points. -/
structure Placement where
  /-- The new space. -/
  next : Space triangle wedge (Option X)
  keep (u v : X) : next.lab (some u) (some v) = H.lab u v

end Space

open Space

variable {X : Type} (H : Space triangle wedge X)

/-- A new point at the odd distance `h` from `x` with the labels `a` from `x` and `b` to `y`. -/
theorem place (x y : X) (a b h : ℕ) (hp : 0 < h) (odd : h % 2 = 1) (ap : a ≠ 0) (al : a < 5)
    (endY : H.tone x h (fuse a) y = fuse b) (agree : x = y → a = b)
    (tw : a = 2 → b = 2 → (wedge = true → H.lab x y ≠ 4) ∧ (triangle = true → H.lab x y ≠ 2))
    (left : a = 2 → ∀ w, H.lab x w = 2 → wedge = true → H.tone x h (fuse a) w ≠ 4)
    (right : b = 2 → ∀ w, H.lab y w = 2 → wedge = true → H.tone x h (fuse a) w ≠ 4) :
    ∃ P : Placement H, P.next.lab (some x) none = a ∧ P.next.lab none (some y) = b := by
  classical
  let t := H.tone x h (fuse a)
  have tx : t x = fuse a := by simp [t, tone, H.d_self, hp]
  have ty : t y = fuse b := endY
  have tn (w) : t w ≠ 2 := by
    dsimp [t, tone]
    split <;> apply fuse_ne_two
  let mark (w : X) := (w = x ∧ a = 2) ∨ (w = y ∧ b = 2)
  let row (w : X) := if mark w then 2 else t w
  have rm (w) : row w = 2 ↔ mark w := by
    by_cases hm : mark w <;> simp [row, hm, tn]
  have rf (w) : row w = 4 ↔ t w = 4 := by
    by_cases hm : mark w
    · simp only [row, ite_eq_left hm]
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [tx, fuse]
      · simp [ty, fuse]
    · simp [row, hm]
  have rh (w) : fuse (row w) = t w := by
    by_cases hm : mark w
    · rw [show row w = 2 from (rm w).2 hm]
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact tx.symm
      · exact ty.symm
    · simp only [row, ite_eq_right hm, t, tone]
      split <;> apply fuse_fuse
  have rp (w) : row w ≠ 0 := by
    simp only [row]
    split
    · decide
    · simp only [t, tone]
      split
      · exact fun z => ap ((fuse_eq_zero _).1 z)
      · intro z
        have eq := (H.lab_eq_zero x w).1 ((fuse_eq_zero _).1 z)
        subst w
        simp_all [H.d_self]
  have rb (w) : row w < 5 := by
    simp only [row]
    split
    · decide
    · simp only [t, tone]
      split
      · exact fuse_lt al
      · exact fuse_lt (H.lab_lt _ _)
  have twice (u v) (ru : row u = 2) (rv : row v = 2) :
      (wedge = true → H.lab u v ≠ 4) ∧ (triangle = true → H.lab u v ≠ 2) := by
    rcases (rm u).1 ru with ⟨rfl, ha⟩ | ⟨rfl, hb⟩ <;>
      rcases (rm v).1 rv with ⟨rfl, ha'⟩ | ⟨rfl, hb'⟩
    · simp [H.lab_self]
    · exact tw ha hb'
    · rw [H.lab_symm]
      exact tw ha' hb
    · simp [H.lab_self]
  have once (u v) (ru : row u = 2) (e : H.lab u v = 2) (hw : wedge = true) : row v ≠ 4 := by
    intro rv
    rcases (rm u).1 ru with ⟨rfl, ha⟩ | ⟨rfl, hb⟩
    · exact left ha _ e hw ((rf _).1 rv)
    · exact right hb _ e hw ((rf _).1 rv)
  refine ⟨⟨H.insert x h (fuse a) hp odd row rh rp rb twice once, fun _ _ => rfl⟩, ?_, ?_⟩
  · change row x = a
    by_cases ha : a = 2
    · exact ((rm x).2 (.inl ⟨rfl, ha⟩)).trans ha.symm
    · have nm : ¬ mark x := by
        rintro (⟨_, ha'⟩ | ⟨eq, hb⟩)
        · contradiction
        · exact ha ((agree eq).trans hb)
      simp [row, nm, tx, fuse, ha]
  · change row y = b
    by_cases hb : b = 2
    · exact ((rm y).2 (.inr ⟨rfl, hb⟩)).trans hb.symm
    · have nm : ¬ mark y := by
        rintro (⟨eq, ha⟩ | ⟨_, hb'⟩)
        · exact hb ((agree eq.symm).symm.trans ha)
        · contradiction
      simp [row, nm, ty, fuse, hb]

/-- A witness of two atoms of the same hue, far from all points. -/
theorem place_far (x y : X) (a b : ℕ) (ap : a ≠ 0) (al : a < 5) (same : fuse a = fuse b)
    (agree : x = y → a = b)
    (tw : a = 2 → b = 2 → (wedge = true → H.lab x y ≠ 4) ∧ (triangle = true → H.lab x y ≠ 2)) :
    ∃ P : Placement H, P.next.lab (some x) none = a ∧ P.next.lab none (some y) = b := by
  let h := 2 * H.bound + 1
  have tone_eq (w) : H.tone x h (fuse a) w = fuse a := by
    have bd := H.le_bound x w
    simp [tone, h, show 2 * H.d x w < 2 * H.bound + 1 by omega]
  apply place H x y a b h (by omega) (by omega) ap al ((tone_eq y).trans same) agree tw
  · intro ha w _ _
    rw [tone_eq, ha]
    decide
  · intro hb w _ _
    rw [tone_eq, same, hb]
    decide

/-- A witness of two atoms of different hues, just below the distance of `x` and `y`, or right
next to `x` for a cycle `(4, 2)` if `wedge` holds. -/
theorem place_near (x y : X) (a b : ℕ) (ap : a ≠ 0) (al : a < 5) (xy : x ≠ y)
    (diff : fuse a ≠ fuse b) (base : fuse (H.lab x y) = fuse b)
    (missing : ¬ ∃ w, H.lab x w = a ∧ H.lab w y = b)
    (edge : wedge = true → a = 4 → b = 2 → H.lab x y ≠ 2) :
    ∃ P : Placement H, P.next.lab (some x) none = a ∧ P.next.lab none (some y) = b := by
  classical
  have pos : 0 < H.d x y := Nat.pos_of_ne_zero fun e => xy ((H.d_eq_zero x y).1 e)
  let h := if wedge = true ∧ a = 4 ∧ b = 2 then 1 else 2 * H.d x y - 1
  have hp : 0 < h := by
    dsimp [h]
    split <;> omega
  have odd : h % 2 = 1 := by
    dsimp [h]
    split <;> omega
  have cut : h ≤ 2 * H.d x y := by
    dsimp [h]
    split <;> omega
  apply place H x y a b h hp odd ap al (by simp [tone, not_lt.mpr cut, base])
    (fun e => (xy e).elim) (by intro ha hb; simp_all)
  · intro ha w e _
    simp [tone, ha, e, fuse]
  · intro hb w yw hw
    by_cases ha : a = 4
    · have eqh : h = 1 := by simp [h, hw, ha, hb]
      by_cases eq : w = x
      · subst w
        exact ((edge hw ha hb) ((H.lab_symm x y).trans yw)).elim
      · have nz : H.d x w ≠ 0 := fun q => eq ((H.d_eq_zero x w).1 q).symm
        simp only [tone, eqh, show ¬ 2 * H.d x w < 1 by omega, ↓reduceIte]
        exact fun bad => missing ⟨w, ((fuse_eq_four _).1 bad).trans ha.symm,
          (H.lab_symm w y).trans (yw.trans hb.symm)⟩
    · have eqh : h = 2 * H.d x y - 1 := by simp [h, ha]
      simp only [tone, eqh]
      split
      · exact fun bad => ha ((fuse_eq_four _).1 bad)
      next ge =>
        have dist : H.d x y ≤ H.d x w := by omega
        rcases eq_or_lt_of_le dist with eq | lt
        · rw [H.hue, ← eq, ← H.hue, base, hb]
          decide
        · have u := H.ultra x w y
          have v := H.ultra y w x
          rw [H.symm w y] at u
          rw [H.symm y x, H.symm w x] at v
          have eq : H.d x w = H.d y w := by omega
          rw [H.hue, eq, ← H.hue, yw]
          decide

theorem exists_placement (x : X) : Nonempty (Placement H) := by
  obtain ⟨P, -, -⟩ := place_far H x x 1 1 (by decide) (by decide) rfl (fun _ => rfl) (by simp)
  exact ⟨P⟩

/-- Every allowed cycle on a pair of points gets a witness in a space with one more point. -/
theorem fill (x y : X) (a b : ℕ) (al : a < 5) (bl : b < 5)
    (g : Legal triangle wedge a b (H.lab x y)) :
    ∃ P : Placement H, ∃ z, P.next.lab (some x) z = a ∧ P.next.lab z (some y) = b := by
  classical
  by_cases old : ∃ w, H.lab x w = a ∧ H.lab w y = b
  · obtain ⟨P⟩ := exists_placement H x
    obtain ⟨w, p, q⟩ := old
    exact ⟨P, some w, (P.keep x w).trans p, (P.keep w y).trans q⟩
  have ap : a ≠ 0 := fun e => old ⟨x, (H.lab_self x).trans e.symm, (g.1 e).symm⟩
  have bp : b ≠ 0 := fun e => old ⟨y, (g.2.1 e).symm, (H.lab_self y).trans e.symm⟩
  have agree (e : x = y) : a = b := g.2.2.1 ((H.lab_eq_zero x y).2 e)
  by_cases same : fuse a = fuse b
  · obtain ⟨P, hx, hy⟩ := place_far H x y a b ap al same agree g.2.2.2.2.1
    exact ⟨P, none, hx, hy⟩
  have xy : x ≠ y := fun e => same (congrArg fuse (agree e))
  rcases g.2.2.2.1 with e | e | e
  · contradiction
  · have gs := g.swap
    rw [H.lab_symm x y] at gs e
    have miss : ¬ ∃ w, H.lab y w = b ∧ H.lab w x = a := by
      rintro ⟨w, p, q⟩
      exact old ⟨w, (H.lab_symm x w).trans q, (H.lab_symm w y).trans p⟩
    obtain ⟨P, hy, hx⟩ := place_near H y x b a bp bl (Ne.symm xy) (Ne.symm same) e.symm miss
      (fun hw hb ha he => (gs.2.2.2.2.2.2 ha he).1 hw hb)
    exact ⟨P, none, (P.next.lab_symm _ _).trans hx, (P.next.lab_symm _ _).trans hy⟩
  · obtain ⟨P, hx, hy⟩ := place_near H x y a b ap al xy same e.symm old
      (fun hw ha hb he => (g.2.2.2.2.2.2 hb he).1 hw ha)
    exact ⟨P, none, hx, hy⟩

/-- The space with one point. -/
def one (triangle wedge : Bool) : Space triangle wedge Unit where
  d _ _ := 0
  bound := 0
  le_bound := by simp
  symm := by simp
  d_eq_zero := by simp
  ultra := by simp
  lab _ _ := 0
  paint _ := 0
  paint_zero := rfl
  hue := by simp [fuse]
  lab_lt := by decide
  lab_symm := by simp
  lab_eq_zero := by simp
  marked := by simp

/-- An enumeration of the points of a finite space by an initial segment of the numbers. -/
structure Index (X : Type) (n : ℕ) where
  /-- The point number `i`. -/
  v : ℕ → X
  inj : ∀ i < n, ∀ j < n, v i = v j → i = j
  onto : ∀ x, ∃ i < n, v i = x

/-- The enumeration with the new point last. -/
def Index.grow {n : ℕ} (E : Index X n) : Index (Option X) (n + 1) where
  v i := if i < n then some (E.v i) else none
  inj i hi j hj := by
    split <;> split
    · intro e
      exact E.inj i (by assumption) j (by assumption) (Option.some.inj e)
    · simp
    · simp
    · omega
  onto x := by
    cases x with
    | none => exact ⟨n, by omega, by simp⟩
    | some x =>
      obtain ⟨i, hi, rfl⟩ := E.onto x
      exact ⟨i, by omega, by simp [hi]⟩

/-- The table of the atoms of an algebra whose atom `c` has the role `σ c`, for an enumerated
space: `τ` is the inverse of `σ`. -/
def tab {n : ℕ} (τ : ℕ → ℕ) (E : Index X n) (H : Space triangle wedge X) : Patches.Table :=
  ⟨n, fun i j => τ (H.lab (E.v i) (E.v j))⟩

/-- An algebra whose atoms have the roles `σ`, with the inverse `τ`, has a representation. -/
theorem exists_rep (C : CycleCode) (hC : C.Lawful) (hk : C.k = 5) (σ τ : ℕ → ℕ)
    (hσ : ∀ a < 5, σ a < 5 ∧ τ (σ a) = a) (hτ : ∀ a < 5, τ a < 5 ∧ σ (τ a) = a)
    (h0 : σ 0 = 0)
    (law : ∀ a < 5, ∀ b < 5, ∀ c < 5,
      C.cyc a b c = decide (Legal triangle wedge (σ a) (σ b) (σ c))) :
    ∃ X : Type, Nonempty X ∧ Nonempty (C.Rep X) := by
  classical
  have hτ0 : τ 0 = 0 := by
    have := (hσ 0 (by decide)).2
    rwa [h0] at this
  let G (S : Patches.Table) :=
    ∃ (X : Type) (H : Space triangle wedge X) (E : Index X S.size), S = tab τ E H
  apply Patches.exists_rep_of_extensions C hC G
  · let E : Index Unit 1 := ⟨fun _ => (), by omega, fun _ => ⟨0, by decide, rfl⟩⟩
    exact ⟨tab τ E (one triangle wedge), ⟨Unit, one triangle wedge, E, rfl⟩, Nat.one_pos⟩
  · rintro S ⟨X, H, E, hS⟩
    have hl (i j : ℕ) : S.lab i j = τ (H.lab (E.v i) (E.v j)) :=
      congrArg (fun T : Patches.Table => T.lab i j) hS
    refine ⟨fun _ _ => by rw [hl, hk]; exact (hτ _ (H.lab_lt _ _)).1, fun {i j} hi hj => ?_,
      fun _ _ _ => ?_⟩
    · rw [hl]
      constructor
      · intro e
        have := (hτ _ (H.lab_lt (E.v i) (E.v j))).2
        rw [e, h0, eq_comm, H.lab_eq_zero] at this
        exact E.inj i hi j hj this
      · rintro rfl
        rw [H.lab_self, hτ0]
    · have t (u v : X) := hτ _ (H.lab_lt u v)
      rw [hl, hl, hl, law _ (t _ _).1 _ (t _ _).1 _ (t _ _).1, (t _ _).2, (t _ _).2, (t _ _).2]
      exact decide_eq_true (H.legal _ _ _)
  · rintro S ⟨X, H, E, hS⟩ i j a b
    have hl (i j : ℕ) : S.lab i j = τ (H.lab (E.v i) (E.v j)) :=
      congrArg (fun T : Patches.Table => T.lab i j) hS
    let active := i < S.size ∧ j < S.size ∧ a < 5 ∧ b < 5 ∧
      C.cyc a b (τ (H.lab (E.v i) (E.v j))) = true
    have pick : ∃ P : Placement H, active → ∃ z,
        P.next.lab (some (E.v i)) z = σ a ∧ P.next.lab z (some (E.v j)) = σ b := by
      by_cases h : active
      · obtain ⟨-, -, al, bl, cy⟩ := h
        have hl := H.lab_lt (E.v i) (E.v j)
        rw [law _ al _ bl _ (hτ _ hl).1, (hτ _ hl).2] at cy
        obtain ⟨P, w⟩ := fill H _ _ _ _ (hσ a al).1 (hσ b bl).1 (of_decide_eq_true cy)
        exact ⟨P, fun _ => w⟩
      · obtain ⟨P⟩ := exists_placement H (E.v 0)
        exact ⟨P, fun e => (h e).elim⟩
    obtain ⟨P, pick⟩ := pick
    refine ⟨tab τ E.grow P.next, ⟨Option X, P.next, E.grow, rfl⟩,
      ⟨Nat.le_succ _, fun u hu v hv => ?_⟩, fun hi hj al bl cy => ?_⟩
    · change τ (P.next.lab (E.grow.v u) (E.grow.v v)) = S.lab u v
      simp [Index.grow, hu, hv, P.keep, hl]
    · rw [hk] at al bl
      rw [hl] at cy
      obtain ⟨z, p, q⟩ := pick ⟨hi, hj, al, bl, cy⟩
      obtain ⟨k, hk', ek⟩ := E.grow.onto z
      refine ⟨k, hk', ?_, ?_⟩
      · change τ (P.next.lab (E.grow.v i) (E.grow.v k)) = a
        rw [ek]
        simpa [Index.grow, hi, p] using (hσ a al).2
      · change τ (P.next.lab (E.grow.v k) (E.grow.v j)) = b
        rw [ek]
        simpa [Index.grow, hj, q] using (hσ b bl).2

end MarkedUltrametric

namespace CycleCode

/-- The role of the atom `a` in a list of roles. -/
def role (roles : List ℕ) (a : ℕ) : ℕ := roles.getD a 0

/-- The atom with the role `r` in a list of roles. -/
def ofRole (roles : List ℕ) (r : ℕ) : ℕ := roles.idxOf r

/-- The atoms of `C` have the roles `roles` (a permutation of `0, ..., 4` that fixes `0`), and its
cycles are the triangles of roles that `MarkedUltrametric.Legal` allows. -/
def IsMarkedUltrametric (C : CycleCode) (roles : List ℕ) (triangle wedge : Bool) : Prop :=
  C.k = 5 ∧ role roles 0 = 0 ∧
  (∀ a < 5, role roles a < 5 ∧ ofRole roles (role roles a) = a) ∧
  (∀ r < 5, ofRole roles r < 5 ∧ role roles (ofRole roles r) = r) ∧
  ∀ a < 5, ∀ b < 5, ∀ c < 5, C.cyc a b c =
    decide (MarkedUltrametric.Legal triangle wedge (role roles a) (role roles b) (role roles c))

instance (C : CycleCode) (roles : List ℕ) (triangle wedge : Bool) :
    Decidable (C.IsMarkedUltrametric roles triangle wedge) := by
  unfold IsMarkedUltrametric
  infer_instance

end CycleCode

namespace IntegralAtom

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is representable when its atoms have the roles `roles`
of a marked ultrametric space in which `triangle` and `wedge` say whether a triangle with two
marked edges may have a marked edge or an edge of the role `4`
(`CycleCode.IsMarkedUltrametric`). -/
theorem representable_of_markedUltrametric {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))] (roles : List ℕ)
    (triangle wedge : Bool)
    (h : decide ((cycleCode g).IsMarkedUltrametric roles triangle wedge) = true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  obtain ⟨hk, h0, hσ, hτ, law⟩ := of_decide_eq_true h
  obtain ⟨X, hX, hR⟩ :=
    MarkedUltrametric.exists_rep _ (cycleCodeSound g).lawful hk _ _ hσ hτ h0 law
  exact (cycleCodeSound g).representable_iff.mpr ⟨X, hX, hR⟩

end IntegralAtom

end Cslib.RelationAlgebra
