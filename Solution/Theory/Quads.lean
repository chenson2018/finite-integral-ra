/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Patches

/-!
# Representations from rules that keep a class of four-point networks

A representation is built one point at a time, as with a local strategy
(`Solution.Theory.Strategy`): to witness a cycle `(a, b)` on a pair `(x, y)` labelled `c`, a new
point `z` is added, and its label to an old point `v` is `row p q`, a function of the labels `p`
from `x` and `q` from `y` to `v`. Unlike a local strategy, the rule is applied only when the
cycle has no witness yet, so the pair `(p, q) = (a, b˘)` of an old witness never occurs, and the
networks keep a stronger invariant than the triangles: every four points `x, y, z, w` form an
*admitted quartet*, given by the six labels `xy, xz, yz, xw, yw, zw` (`Quads.Age`). Whether a rule
keeps this invariant is a finite condition (`Quads.RuleOK`): for the new point and three old
points `u, v, w`, the quartet is admitted whenever the quartets of `x` or `y` with `u, v, w` and
the quartets `x, y` with two of them are (five points at a time). Every quartet with the new
point and its repetitions then follows from laws of the admitted quartets: they are closed under
a rotation of the four points, give cycles on their triangles, and contain the quartets with
repeated points that come from cycles (`Quads.Age.Lawful`).

The networks of the construction extend each other, but do not always grow: a cycle that already
has a witness needs no new point (`Quads.exists_rep_of_monotone`). The main results are
`Quads.exists_rep` and `IntegralAtom.representable_of_quads`, whose hypotheses are computations
that `decide +kernel` checks: `Quads.Data.checkAge` for the admitted quartets,
`Quads.Data.checkRule` for each rule (the condition for all three old points is tested for all
labels between them at once, as one comparison of numbers with a field for each third point),
and `Quads.Data.checkCover` for the cover of all cycles by the rules.

This construction and its first certificate, for $736_{1316}$, are due to another agent.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Quads

open RACert CycleCode FastRef Patches

/-! ### The limit of networks that extend each other -/

/-- A class of finite networks of a coded atom structure `C` in which every cycle on a pair of
points has a witness in a network of the class that extends it gives a representation. -/
theorem exists_rep_of_monotone (C : CycleCode) (G : Table → Prop)
    (start : ∃ S, G S ∧ 0 < S.size) (net : ∀ {S}, G S → C.IsNet S.size S.lab)
    (ext : ∀ {S}, G S → ∀ i j a b : ℕ, ∃ T, G T ∧ S.Extends T ∧
      (i < S.size → j < S.size → a < C.k → b < C.k → C.cyc a b (S.lab i j) = true →
        ∃ z < T.size, T.lab i z = a ∧ T.lab z j = b)) :
    ∃ X : Type, Nonempty X ∧ Nonempty (C.Rep X) := by
  classical
  obtain ⟨S, hS, hpos⟩ := start
  let step (n : ℕ) (V : {V : Table // G V}) : {W : Table // G W} :=
    let d := defectAt n
    have h := ext V.property d.1 d.2.1 d.2.2.1 d.2.2.2
    ⟨h.choose, h.choose_spec.1⟩
  let seq (n : ℕ) : {V : Table // G V} := Nat.rec ⟨S, hS⟩ step n
  have spec (n : ℕ) : (seq n).val.Extends (seq (n + 1)).val ∧
      (let d := defectAt n
       d.1 < (seq n).val.size → d.2.1 < (seq n).val.size → d.2.2.1 < C.k → d.2.2.2 < C.k →
       C.cyc d.2.2.1 d.2.2.2 ((seq n).val.lab d.1 d.2.1) = true →
       ∃ z < (seq (n + 1)).val.size, (seq (n + 1)).val.lab d.1 z = d.2.2.1 ∧
         (seq (n + 1)).val.lab z d.2.1 = d.2.2.2) :=
    (ext (seq n).property _ _ _ _).choose_spec.2
  have mono {m n : ℕ} (h : m ≤ n) : (seq m).val.Extends (seq n).val := by
    induction n, h using Nat.le_induction with
    | base => exact Table.Extends.refl _
    | succ n _ ih => exact ih.trans (spec n).1
  let X := {i : ℕ // ∃ n, i < (seq n).val.size}
  let at_ (x : X) : ℕ := x.property.choose
  have occurs (x : X) : x.val < (seq (at_ x)).val.size := x.property.choose_spec
  let L (x y : X) := (seq (max (at_ x) (at_ y))).val.lab x y
  have big {x : X} {n : ℕ} (h : at_ x ≤ n) : x.val < (seq n).val.size :=
    (occurs x).trans_le (mono h).1
  have agree {n : ℕ} {x y : X} (hx : x.val < (seq n).val.size) (hy : y.val < (seq n).val.size) :
      L x y = (seq n).val.lab x y := by
    have hx' := big (le_max_left (at_ x) (at_ y))
    have hy' := big (le_max_right (at_ x) (at_ y))
    rcases le_total (max (at_ x) (at_ y)) n with h | h
    · exact ((mono h).2 _ hx' _ hy').symm
    · exact (mono h).2 _ hx _ hy
  refine ⟨X, ⟨⟨0, 0, hpos⟩⟩, ⟨⟨L, fun x y => ?_, fun x y => ?_, fun x y z => ?_,
    fun x y a b ha hb h => ?_⟩⟩⟩
  · exact (net (seq _).property).lt (big (le_max_left ..)) (big (le_max_right ..))
  · exact ((net (seq _).property).eq_zero_iff (big (le_max_left ..))
      (big (le_max_right ..))).trans Subtype.val_injective.eq_iff
  · let n := max (max (at_ x) (at_ y)) (at_ z)
    have hx := big ((le_max_left (at_ x) (at_ y)).trans (le_max_left _ (at_ z)))
    have hy := big ((le_max_right (at_ x) (at_ y)).trans (le_max_left _ (at_ z)))
    have hz := big (le_max_right (max (at_ x) (at_ y)) (at_ z))
    rw [agree hx hz, agree hz hy, agree hx hy]
    exact (net (seq n).property).cyc hx hy hz
  · let n := Nat.pair (Nat.pair (Nat.pair x.val y.val) (Nat.pair a b)) (max (at_ x) (at_ y))
    have ge : max (at_ x) (at_ y) ≤ n := Nat.right_le_pair _ _
    have hx := big ((le_max_left (at_ x) (at_ y)).trans ge)
    have hy := big ((le_max_right (at_ x) (at_ y)).trans ge)
    have d : defectAt n = (x.val, y.val, a, b) := by simp [n, defectAt]
    have hit := (spec n).2
    dsimp only at hit
    rw [d] at hit
    dsimp only at hit
    obtain ⟨z, hz, h₁, h₂⟩ := hit hx hy ha hb ((agree hx hy) ▸ h)
    let w : X := ⟨z, n + 1, hz⟩
    have hw : w.val < (seq (n + 1)).val.size := hz
    have up := (spec n).1.1
    exact ⟨w, (agree (n := n + 1) (hx.trans_le up) hw).trans h₁,
      (agree (n := n + 1) hw (hy.trans_le up)).trans h₂⟩

/-! ### Admitted quartets -/

/-- The admitted quartets for a coded atom structure `base`: `good xy xz yz xw yw zw` for the
labels of four points `x, y, z, w`. -/
structure Age where
  /-- The atom structure of the algebra. -/
  base : CycleCode
  /-- The admitted quartets. -/
  good : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

/-- The laws of admitted quartets: their triangles are cycles, they are closed under the rotation
`(x, y, z, w) ↦ (y, z, w, x)`, and they contain the quartets with repeated points that come from
cycles. -/
structure Age.Lawful (D : Age) : Prop where
  base : D.base.Lawful
  triangle {a b d c e f : ℕ} : a < D.base.k → b < D.base.k → d < D.base.k → c < D.base.k →
    e < D.base.k → f < D.base.k → D.good a b d c e f = true → D.base.cyc a d b = true
  rotate {a b d c e f : ℕ} : a < D.base.k → b < D.base.k → d < D.base.k → c < D.base.k →
    e < D.base.k → f < D.base.k → D.good a b d c e f = true →
      D.good d e f (D.base.conv a) (D.base.conv b) (D.base.conv c) = true
  adjacent {a d b : ℕ} : a < D.base.k → d < D.base.k → b < D.base.k →
    D.base.cyc a d b = true → D.good 0 a a b b d = true
  opposite {a d b : ℕ} : a < D.base.k → d < D.base.k → b < D.base.k →
    D.base.cyc a d b = true → D.good a 0 (D.base.conv a) b d b = true
  triple {a : ℕ} : a < D.base.k → D.good 0 0 0 a a a = true

/-- A network whose quartets are admitted. -/
structure IsNet (D : Age) (S : Table) : Prop where
  lt {i j : ℕ} : i < S.size → j < S.size → S.lab i j < D.base.k
  eq_zero_iff {i j : ℕ} : i < S.size → j < S.size → (S.lab i j = 0 ↔ i = j)
  conv {i j : ℕ} : i < S.size → j < S.size → S.lab j i = D.base.conv (S.lab i j)
  four {x y z w : ℕ} : x < S.size → y < S.size → z < S.size → w < S.size →
    D.good (S.lab x y) (S.lab x z) (S.lab y z) (S.lab x w) (S.lab y w) (S.lab z w) = true

theorem IsNet.cyc {D : Age} (hD : D.Lawful) {S : Table} (hS : IsNet D S) {x y z : ℕ}
    (hx : x < S.size) (hy : y < S.size) (hz : z < S.size) :
    D.base.cyc (S.lab x y) (S.lab y z) (S.lab x z) = true :=
  hD.triangle (hS.lt hx hy) (hS.lt hx hz) (hS.lt hy hz) (hS.lt hx hz) (hS.lt hy hz)
    (hS.lt hz hz) (hS.four hx hy hz hz)

/-! ### Rules -/

/-- A rule for the cycle `(a, b)` on a pair labelled `c`: the label `row p q` from the new point
to an old point with the labels `p`, `q` from the two ends. -/
structure Rule where
  /-- The label of the pair. -/
  chord : ℕ
  /-- The label from the first end to the witness. -/
  left : ℕ
  /-- The label from the witness to the second end. -/
  right : ℕ
  /-- The label from the witness to an old point. -/
  row : ℕ → ℕ → ℕ

namespace Rule

variable (D : Age) (P : Rule)

/-- The pairs of labels `(p, q)` that occur at an old point when the cycle has no witness: the
quartet of `x`, `y` and the point twice is admitted, and the point is no witness. -/
def Used (p q : ℕ) : Prop :=
  p < D.base.k ∧ q < D.base.k ∧ D.good P.chord p q p q 0 = true ∧
    ¬(p = P.left ∧ D.base.conv q = P.right)

/-- The conditions under which the rule keeps the admitted quartets. -/
structure IsOK : Prop where
  left_ne : P.left ≠ 0
  right_ne : P.right ≠ 0
  row_lt {p q : ℕ} : P.Used D p q → P.row p q < D.base.k
  row_ne {p q : ℕ} : P.Used D p q → P.row p q ≠ 0
  left : D.base.conv (P.row 0 (D.base.conv P.chord)) = P.left
  right : P.row P.chord 0 = P.right
  closure {p₁ q₁ p₂ q₂ p₃ q₃ d e f : ℕ} : P.Used D p₁ q₁ → P.Used D p₂ q₂ → P.Used D p₃ q₃ →
    d < D.base.k → e < D.base.k → f < D.base.k →
    D.good P.chord p₁ q₁ p₂ q₂ d = true → D.good P.chord p₁ q₁ p₃ q₃ e = true →
    D.good P.chord p₂ q₂ p₃ q₃ f = true → D.good p₁ p₂ d p₃ e f = true →
    D.good q₁ q₂ d q₃ e f = true →
    D.good (P.row p₁ q₁) (P.row p₂ q₂) d (P.row p₃ q₃) e f = true

end Rule

/-- The table with a new point, the last one, whose labels to the old points are given by the
rule `P` for the pair `(x, y)`. -/
def addPoint (D : Age) (P : Rule) (S : Table) (x y : ℕ) : Table where
  size := S.size + 1
  lab i j :=
    if i < S.size then
      if j < S.size then S.lab i j else D.base.conv (P.row (S.lab x i) (S.lab y i))
    else if j < S.size then P.row (S.lab x j) (S.lab y j) else 0

section Push

variable {D : Age} {P : Rule} {S : Table} {x y : ℕ}

theorem addPoint_oo {i j : ℕ} (hi : i < S.size) (hj : j < S.size) :
    (addPoint D P S x y).lab i j = S.lab i j := by
  simp [addPoint, hi, hj]

theorem addPoint_no {i j : ℕ} (hi : ¬i < S.size) (hj : j < S.size) :
    (addPoint D P S x y).lab i j = P.row (S.lab x j) (S.lab y j) := by simp [addPoint, hi, hj]

theorem addPoint_on {i j : ℕ} (hi : i < S.size) (hj : ¬j < S.size) :
    (addPoint D P S x y).lab i j = D.base.conv (P.row (S.lab x i) (S.lab y i)) := by
  simp [addPoint, hi, hj]

theorem addPoint_nn {i j : ℕ} (hi : ¬i < S.size) (hj : ¬j < S.size) :
    (addPoint D P S x y).lab i j = 0 := by
  simp [addPoint, hi, hj]

theorem extends_addPoint : S.Extends (addPoint D P S x y) :=
  ⟨Nat.le_succ _, fun _ hi _ hj => addPoint_oo hi hj⟩

/-- Adding a point by a rule that satisfies `Rule.IsOK` to a network that has no witness of its
cycle on `(x, y)` gives a network. -/
theorem IsNet.addPoint (hD : D.Lawful) (hP : P.IsOK D) (hS : IsNet D S) (hx : x < S.size)
    (hy : y < S.size) (hc : S.lab x y = P.chord)
    (hmiss : ∀ t < S.size, ¬(S.lab x t = P.left ∧ S.lab t y = P.right)) :
    IsNet D (Quads.addPoint D P S x y) := by
  set n := S.size
  set f := (Quads.addPoint D P S x y).lab
  have hk := hD.base
  -- the pair of labels of an old point
  have used {v : ℕ} (hv : v < n) : P.Used D (S.lab x v) (S.lab y v) := by
    have h4 := hS.four hx hy hv hv
    rw [(hS.eq_zero_iff hv hv).mpr rfl, hc] at h4
    refine ⟨hS.lt hx hv, hS.lt hy hv, h4, fun ⟨h₁, h₂⟩ => hmiss v hv ⟨h₁, ?_⟩⟩
    rw [hS.conv hy hv]; exact h₂
  let r (v : ℕ) := P.row (S.lab x v) (S.lab y v)
  have rlt {v : ℕ} (hv : v < n) : r v < D.base.k := hP.row_lt (used hv)
  have oo {i j : ℕ} (hi : i < n) (hj : j < n) : f i j = S.lab i j := addPoint_oo hi hj
  have no {j : ℕ} (hj : j < n) : f n j = r j := addPoint_no (Nat.lt_irrefl _) hj
  have on {i : ℕ} (hi : i < n) : f i n = D.base.conv (r i) := addPoint_on hi (Nat.lt_irrefl _)
  have nn : f n n = 0 := addPoint_nn (Nat.lt_irrefl _) (Nat.lt_irrefl _)
  have split {i : ℕ} (hi : i < n + 1) : i < n ∨ i = n := Nat.lt_succ_iff_lt_or_eq.mp hi
  have lt {i j : ℕ} (hi : i < n + 1) (hj : j < n + 1) : f i j < D.base.k := by
    rcases split hi with hi | rfl <;> rcases split hj with hj | rfl
    · rw [oo hi hj]; exact hS.lt hi hj
    · rw [on hi]; exact hk.conv_lt (rlt hi)
    · rw [no hj]; exact rlt hj
    · rw [nn]; exact hk.pos
  have conv {i j : ℕ} (hi : i < n + 1) (hj : j < n + 1) : f j i = D.base.conv (f i j) := by
    rcases split hi with hi | rfl <;> rcases split hj with hj | rfl
    · rw [oo hj hi, oo hi hj]; exact hS.conv hi hj
    · rw [no hi, on hi, hk.conv_conv (rlt hi)]
    · rw [on hj, no hj]
    · rw [nn, hk.conv_zero]
  -- the quartets with the new point first and three old points
  let Q (a b c d : ℕ) := D.good (f a b) (f a c) (f b c) (f a d) (f b d) (f c d)
  have rot {a b c d : ℕ} (ha : a < n + 1) (hb : b < n + 1) (hc : c < n + 1) (hd : d < n + 1)
      (g : Q a b c d = true) : Q b c d a = true := by
    simp only [Q] at g ⊢
    rw [conv ha hb, conv ha hc, conv ha hd]
    exact hD.rotate (lt ha hb) (lt ha hc) (lt hb hc) (lt ha hd) (lt hb hd) (lt hc hd) g
  have qn {u v w : ℕ} (hu : u < n) (hv : v < n) (hw : w < n) : Q n u v w = true := by
    simp only [Q]
    rw [no hu, no hv, no hw, oo hu hv, oo hu hw, oo hv hw]
    have h₁ := hS.four hx hy hu hv
    have h₂ := hS.four hx hy hu hw
    have h₃ := hS.four hx hy hv hw
    rw [hc] at h₁ h₂ h₃
    exact hP.closure (used hu) (used hv) (used hw) (hS.lt hu hv) (hS.lt hu hw) (hS.lt hv hw)
      h₁ h₂ h₃ (hS.four hx hu hv hw) (hS.four hy hu hv hw)
  have tri {u v : ℕ} (hu : u < n) (hv : v < n) : D.base.cyc (r u) (S.lab u v) (r v) = true := by
    have h := qn hu hv hv
    simp only [Q] at h
    rw [no hu, no hv, oo hu hv, oo hv hv] at h
    exact hD.triangle (rlt hu) (rlt hv) (hS.lt hu hv) (rlt hv) (hS.lt hu hv) (hS.lt hv hv) h
  have qa {u v : ℕ} (hu : u < n) (hv : v < n) : Q n n u v = true := by
    simp only [Q]
    rw [nn, no hu, no hv, oo hu hv]
    exact hD.adjacent (rlt hu) (hS.lt hu hv) (rlt hv) (tri hu hv)
  have qo {u v : ℕ} (hu : u < n) (hv : v < n) : Q n u n v = true := by
    simp only [Q]
    rw [nn, no hu, no hv, on hu, oo hu hv]
    exact hD.opposite (rlt hu) (hS.lt hu hv) (rlt hv) (tri hu hv)
  have qt {u : ℕ} (hu : u < n) : Q n n n u = true := by
    simp only [Q]
    rw [nn, no hu]
    exact hD.triple (rlt hu)
  have q0 : Q n n n n = true := by simp only [Q]; rw [nn]; exact hD.triple hk.pos
  have N : n < n + 1 := Nat.lt_succ_self n
  have four {a b c d : ℕ} (ha : a < n + 1) (hb : b < n + 1) (hc : c < n + 1) (hd : d < n + 1) :
      Q a b c d = true := by
    rcases split ha with ha' | rfl <;> rcases split hb with hb' | rfl <;>
      rcases split hc with hc' | rfl <;> rcases split hd with hd' | rfl
    · simp only [Q]; rw [oo ha' hb', oo ha' hc', oo hb' hc', oo ha' hd', oo hb' hd', oo hc' hd']
      exact hS.four ha' hb' hc' hd'
    · exact rot N ha hb hc (qn ha' hb' hc')
    · exact rot hd ha hb N (rot N hd ha hb (qn hd' ha' hb'))
    · exact rot N ha hb N (rot N N ha hb (qa ha' hb'))
    · exact rot hd ha N hc (rot hc hd ha N (rot N hc hd ha (qn hc' hd' ha')))
    · exact rot N ha N hc (qo ha' hc')
    · exact rot hd ha N N (rot N hd ha N (rot N N hd ha (qa hd' ha')))
    · exact rot N ha N N (rot N N ha N (rot N N N ha (qt ha')))
    · exact qn hb' hc' hd'
    · exact rot N N hb hc (qa hb' hc')
    · exact qo hb' hd'
    · exact rot N N hb N (rot N N N hb (qt hb'))
    · exact qa hc' hd'
    · exact rot N N N hc (qt hc')
    · exact qt hd'
    · exact q0
  refine ⟨lt, fun {i j} hi hj => ?_, conv, fun {a b c d} ha hb hc hd => four ha hb hc hd⟩
  change f i j = 0 ↔ i = j
  rcases split hi with hi | rfl <;> rcases split hj with hj | rfl
  · rw [oo hi hj]; exact hS.eq_zero_iff hi hj
  · rw [on hi, hk.conv_eq_zero_iff (rlt hi)]
    exact iff_of_false (hP.row_ne (used hi)) (by omega)
  · rw [no hj]; exact iff_of_false (hP.row_ne (used hj)) (by omega)
  · rw [nn]; exact iff_of_true rfl rfl

end Push

/-! ### The representation -/

/-- Admitted quartets with lawful rules for all cycles of diversity atoms give a representation
of `D.base`. -/
theorem exists_rep {D : Age} (hD : D.Lawful)
    (hR : ∀ c < D.base.k, ∀ a < D.base.k, ∀ b < D.base.k, D.base.cyc a b c = true → a ≠ 0 →
      b ≠ 0 → ∃ P : Rule, P.IsOK D ∧ P.chord = c ∧ P.left = a ∧ P.right = b) :
    ∃ X : Type, Nonempty X ∧ Nonempty (D.base.Rep X) := by
  have hk := hD.base
  refine exists_rep_of_monotone D.base (IsNet D) ⟨⟨1, fun _ _ => 0⟩, ⟨fun _ _ => hk.pos,
    fun hi hj => by simp only [Nat.lt_one_iff] at hi hj; simp [hi, hj],
    fun _ _ => hk.conv_zero.symm, fun _ _ _ _ => hD.triple hk.pos⟩, Nat.one_pos⟩
    (fun hS => ⟨hS.lt, hS.eq_zero_iff, fun hx hy hz => hS.cyc hD hx hz hy⟩) ?_
  intro S hS i j a b
  by_cases hact : i < S.size ∧ j < S.size ∧ a < D.base.k ∧ b < D.base.k ∧
      D.base.cyc a b (S.lab i j) = true ∧ ∀ t < S.size, ¬(S.lab i t = a ∧ S.lab t j = b)
  · obtain ⟨hi, hj, ha, hb, hcyc, hmiss⟩ := hact
    have hc := hS.lt hi hj
    have self {v : ℕ} (hv : v < S.size) : S.lab v v = 0 := (hS.eq_zero_iff hv hv).mpr rfl
    have ha0 : a ≠ 0 := fun h => by
      subst h
      exact hmiss i hi ⟨self hi, (hk.cyc_zero_left hb hc).mp hcyc⟩
    have hb0 : b ≠ 0 := fun h => by
      subst h
      exact hmiss j hj ⟨(hk.cyc_zero_right ha hc).mp hcyc, self hj⟩
    obtain ⟨P, hP, hPc, hPa, hPb⟩ := hR _ hc _ ha _ hb hcyc ha0 hb0
    refine ⟨addPoint D P S i j, hS.addPoint hD hP hi hj hPc.symm (hPa ▸ hPb ▸ hmiss),
      extends_addPoint, fun _ _ _ _ _ => ⟨S.size, Nat.lt_succ_self _, ?_, ?_⟩⟩
    · rw [addPoint_on hi (Nat.lt_irrefl _), self hi, hS.conv hi hj, ← hPc, hP.left, hPa]
    · rw [addPoint_no (Nat.lt_irrefl _) hj, self hj, ← hPc, hP.right, hPb]
  · refine ⟨S, hS, Table.Extends.refl S, fun hi hj ha hb hcyc => ?_⟩
    by_contra h
    exact hact ⟨hi, hj, ha, hb, hcyc, fun t ht h' => h ⟨t, ht, h'⟩⟩

/-! ### Certificates -/

/-- A certificate: the converses of the atoms, the admitted quartets as a mask (bit
`((xy * k + xz) * k + xw) * k ^ 3 + (yz * k + yw) * k + zw`), and the rules, each the list
`[c, a, b, r₀, r₁, ...]` of the cycle `(a, b)` on a pair labelled `c` and the labels
`r (p * k + q)` from the new point to an old point with the labels `p` and `q`. -/
structure Data where
  /-- The converses of the atoms. -/
  conv : List ℕ
  /-- The admitted quartets. -/
  age : ℕ
  /-- The rules. -/
  rules : List (List ℕ)

namespace Data

variable (C : CycleCode) (d : Data)

/-- The number `(a * k + b) * k + c`. -/
noncomputable def idx (k a b c : ℕ) : ℕ := Nat.add (Nat.mul (Nat.add (Nat.mul a k) b) k) c

/-- The admitted quartets of a certificate for the coded atom structure `C`. -/
noncomputable def toAge : Age where
  base := C
  good a b x c e f :=
    bit d.age (Nat.add (Nat.mul (idx C.k a b c) (Nat.mul C.k (Nat.mul C.k C.k))) (idx C.k x e f))

/-- The quartets `(a, b, c | d, e, f)` with the given first three labels, as a mask of the last
three (bit `(d * k + e) * k + f`). -/
noncomputable def shell (k a b c : ℕ) : ℕ :=
  field d.age (Nat.mul (idx k a b c) (Nat.mul k (Nat.mul k k))) (fmask (Nat.mul k (Nat.mul k k)))

/-- The rule number `i`. -/
noncomputable def rule (i : ℕ) : Rule :=
  let e := nth [] d.rules i
  ⟨nth 0 e 0, nth 0 e 1, nth 0 e 2, fun p q =>
    nth 0 e (Nat.add 3 (Nat.add (Nat.mul p (List.length d.conv)) q))⟩

/-- The `k * k` numbers `f p q`, cut to `L` bits, in the fields `p * k + q` of `L` bits. -/
noncomputable def fields (k L : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  cat L (fmask L) (fun j => f (Nat.div j k) (Nat.mod j k)) (Nat.mul k k)

theorem testBit_fields {k L : ℕ} {f : ℕ → ℕ → ℕ} {p q b : ℕ} (hp : p < k) (hq : q < k)
    (hb : b < L) : (fields k L f).testBit (L * (p * k + q) + b) = (f p q).testBit b := by
  have hj : p * k + q < k * k := by
    have : (p + 1) * k ≤ k * k := Nat.mul_le_mul_right k hp
    rw [Nat.succ_mul] at this
    omega
  have hd : (p * k + q) / k = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq, Nat.zero_add]
  have hm : (p * k + q) % k = q := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  unfold fields
  rw [testBit_cat (fmask_eq L) _ _ hb]
  change (decide (p * k + q < k * k) && (f ((p * k + q) / k) ((p * k + q) % k)).testBit b) = _
  rw [hd, hm, decide_eq_true hj, Bool.true_and]

/-- The check of the admitted quartets: `Age.Lawful`, with `conv` the converses of `C`. -/
noncomputable def checkAge : Bool :=
  (allRange C.k fun a => Nat.beq (nth 0 d.conv a) (C.conv a)) &&
  (allRange C.k fun a => allRange C.k fun b => allRange C.k fun dd => allRange C.k fun c =>
    allRange C.k fun e => allRange C.k fun f => imp ((d.toAge C).good a b dd c e f)
      (C.cyc a dd b && (d.toAge C).good dd e f (C.conv a) (C.conv b) (C.conv c))) &&
  (allRange C.k fun a => allRange C.k fun dd => allRange C.k fun b => imp (C.cyc a dd b)
    ((d.toAge C).good 0 a a b b dd && (d.toAge C).good a 0 (C.conv a) b dd b)) &&
  allRange C.k fun a => (d.toAge C).good 0 0 0 a a a

section Rules

variable (k i : ℕ)

/-- The admitted quartets as numbers, for an algebra with `k` atoms. -/
noncomputable def good (a b x c e f : ℕ) : Bool := (d.toAge ⟨k, id, 0⟩).good a b x c e f

/-- `Rule.Used` for the rule number `i`, with the converses of the certificate. -/
noncomputable def used (p q : ℕ) : Bool :=
  Nat.blt p k && Nat.blt q k && d.good k (d.rule i).chord p q p q 0 &&
    !(Nat.beq p (d.rule i).left && Nat.beq (nth 0 d.conv q) (d.rule i).right)

/-- The labels `x` of a pair of old points with the labels `(p, q)` and `(u, v)` from the two
ends, as a mask. -/
noncomputable def edge (p q u v : ℕ) : ℕ := maskOf k fun x => d.good k (d.rule i).chord p q u v x

/-- The cylinders of a mask `E` of labels in the first, second or third label of a triple, as
masks of `k ^ 3` bits. -/
noncomputable def cyl₁ (E : ℕ) : ℕ :=
  maskOf (Nat.mul k (Nat.mul k k)) fun j => bit E (Nat.div j (Nat.mul k k))

/-- See `cyl₁`. -/
noncomputable def cyl₂ (E : ℕ) : ℕ :=
  maskOf (Nat.mul k (Nat.mul k k)) fun j => bit E (Nat.mod (Nat.div j k) k)

/-- See `cyl₁`. -/
noncomputable def cyl₃ (E : ℕ) : ℕ := maskOf (Nat.mul k (Nat.mul k k)) fun j => bit E (Nat.mod j k)

/-- For two old points with the labels `(p₁, q₁)` and `(p₂, q₂)`, and every third old point
`(p₃, q₃)` (a field), the labels `(d, e, f)` among the three that the admitted quartets with `x`,
`y` allow. -/
noncomputable def among (p₁ q₁ p₂ q₂ : ℕ) : ℕ :=
  let L := Nat.mul k (Nat.mul k k)
  Nat.land (Nat.land (Nat.land (Nat.land
    (fields k L fun p₃ q₃ =>
      Bool.rec (motive := fun _ => ℕ) 0 (d.shell k p₁ p₂ p₃) (d.used k i p₃ q₃))
    (fields k L fun _ q₃ => d.shell k q₁ q₂ q₃))
    (fields k L fun _ _ => force (d.edge k i p₁ q₁ p₂ q₂) fun E => cyl₁ k E))
    (fields k L fun p₃ q₃ => force (d.edge k i p₁ q₁ p₃ q₃) fun E => cyl₂ k E))
    (fields k L fun p₃ q₃ => force (d.edge k i p₂ q₂ p₃ q₃) fun E => cyl₃ k E)

/-- The admitted quartets of the new point with the old points, as `among`. -/
noncomputable def image (r₁ r₂ : ℕ) : ℕ :=
  fields k (Nat.mul k (Nat.mul k k)) fun p₃ q₃ =>
    force ((d.rule i).row p₃ q₃) fun r₃ => d.shell k r₁ r₂ r₃

/-- The check of the rule number `i`, for an algebra with `k` atoms: `Rule.IsOK`, with the
condition on three old points for every third point and all labels at once. -/
noncomputable def checkRule : Bool :=
  let P := d.rule i
  Nat.blt P.chord k && Nat.blt 0 P.left && Nat.blt P.left k && Nat.blt 0 P.right &&
    Nat.blt P.right k &&
    Nat.blt (P.row 0 (nth 0 d.conv P.chord)) k &&
    Nat.beq (nth 0 d.conv (P.row 0 (nth 0 d.conv P.chord))) P.left &&
    Nat.beq (P.row P.chord 0) P.right &&
    (allRange k fun p => allRange k fun q => imp (d.used k i p q)
      (Nat.blt (P.row p q) k && !Nat.beq (P.row p q) 0)) &&
    allRange k fun p₁ => allRange k fun q₁ => imp (d.used k i p₁ q₁) <|
      allRange k fun p₂ => allRange k fun q₂ => imp (d.used k i p₂ q₂) <|
        force (P.row p₁ q₁) fun r₁ => force (P.row p₂ q₂) fun r₂ =>
          Nat.beq (Nat.land (d.among k i p₁ q₁ p₂ q₂) (d.image k i r₁ r₂))
            (d.among k i p₁ q₁ p₂ q₂)

/-- The check of the `m` rules from the number `lo` on, which is meant to be a theorem of its
own. -/
noncomputable def checkRules (lo m : ℕ) : Bool :=
  allRange m fun j => d.checkRule k (Nat.add lo j)

end Rules

/-- The keys `(c * k + a) * k + b` of the rules, as the bits of a number. -/
noncomputable def keys (k : ℕ) : ℕ :=
  lorL d.rules fun e => Nat.shiftLeft 1 (idx k (nth 0 e 0) (nth 0 e 1) (nth 0 e 2))

/-- The check that every cycle `(a, b, c)` of diversity atoms has a rule. -/
noncomputable def checkCover : Bool :=
  allRange C.k fun c => allRange C.k fun a => allRange C.k fun b =>
    imp (C.cyc a b c && !Nat.beq a 0 && !Nat.beq b 0) (bit (d.keys C.k) (idx C.k c a b))

variable {C d}

/-! ### Soundness of the checks -/

theorem beq_false_iff {a b c e : ℕ} :
    (Nat.beq a b && Nat.beq c e) = false ↔ ¬(a = b ∧ c = e) := by
  rw [← Bool.not_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq]

theorem idx_lt {k a b c : ℕ} (ha : a < k) (hb : b < k) (hc : c < k) :
    idx k a b c < Nat.mul k (Nat.mul k k) := by
  change (a * k + b) * k + c < k * (k * k)
  have h1 : a * k + b < k * k := by
    have : (a + 1) * k ≤ k * k := Nat.mul_le_mul_right k ha
    rw [Nat.succ_mul] at this; omega
  have : (a * k + b + 1) * k ≤ k * k * k := Nat.mul_le_mul_right k h1
  rw [Nat.succ_mul] at this
  rw [← Nat.mul_assoc]; omega

theorem idx_parts {k a b c : ℕ} (hb : b < k) (hc : c < k) :
    Nat.div (idx k a b c) (Nat.mul k k) = a ∧ Nat.mod (Nat.div (idx k a b c) k) k = b ∧
      Nat.mod (idx k a b c) k = c := by
  change ((a * k + b) * k + c) / (k * k) = a ∧ ((a * k + b) * k + c) / k % k = b ∧
    ((a * k + b) * k + c) % k = c
  have hk : 0 < k := by omega
  have e1 : ((a * k + b) * k + c) / k = a * k + b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hc, Nat.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.div_div_eq_div_mul, e1, Nat.add_comm, Nat.add_mul_div_right _ _ hk,
      Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [e1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem idx_inj {k a b c a' b' c' : ℕ} (hb : b < k) (hc : c < k) (hb' : b' < k) (hc' : c' < k)
    (h : idx k a b c = idx k a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  have h1 := idx_parts (a := a) hb hc
  have h2 := idx_parts (a := a') hb' hc'
  rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2⟩

theorem testBit_shell {k a b c x e f : ℕ} (hx : x < k) (he : e < k) (hf : f < k) :
    (d.shell k a b c).testBit (idx k x e f) = d.good k a b x c e f := by
  unfold shell
  rw [fmask_eq, testBit_field, decide_eq_true (idx_lt hx he hf), Bool.true_and]
  change _ = bit d.age _
  rw [bit_eq]
  rfl

theorem testBit_cyl {k E x e f : ℕ} (hx : x < k) (he : e < k) (hf : f < k) :
    (cyl₁ k E).testBit (idx k x e f) = E.testBit x ∧ (cyl₂ k E).testBit (idx k x e f) =
      E.testBit e ∧ (cyl₃ k E).testBit (idx k x e f) = E.testBit f := by
  have hl := idx_lt hx he hf
  obtain ⟨p1, p2, p3⟩ := idx_parts (a := x) he hf
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cyl₁, cyl₂, cyl₃] <;> rw [testBit_maskOf hl, bit_eq]
  · rw [p1]
  · rw [p2]
  · rw [p3]

theorem testBit_edge {k i p q u v x : ℕ} (hx : x < k) :
    (d.edge k i p q u v).testBit x = d.good k (d.rule i).chord p q u v x :=
  testBit_maskOf hx

theorem lawful_of_checkAge (hC : C.Lawful) (h : d.checkAge C = true) :
    (d.toAge C).Lawful ∧ ∀ a < C.k, nth 0 d.conv a = C.conv a := by
  simp only [checkAge, Bool.and_eq_true, allRange_iff, imp_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨hcv, h₁⟩, h₂⟩, h₃⟩ := h
  exact ⟨⟨hC, fun ha hb hd hc he hf g => (h₁ _ ha _ hb _ hd _ hc _ he _ hf g).1,
    fun ha hb hd hc he hf g => (h₁ _ ha _ hb _ hd _ hc _ he _ hf g).2,
    fun ha hd hb g => (h₂ _ ha _ hd _ hb g).1, fun ha hd hb g => (h₂ _ ha _ hd _ hb g).2,
    fun ha => h₃ _ ha⟩, hcv⟩

theorem isOK_of_checkRule (hconv : ∀ a < C.k, nth 0 d.conv a = C.conv a) {i : ℕ}
    (h : d.checkRule C.k i = true) :
    (d.rule i).IsOK (d.toAge C) ∧ (d.rule i).chord < C.k ∧ (d.rule i).left < C.k ∧
      (d.rule i).right < C.k := by
  simp only [checkRule, force_eq, Bool.and_eq_true, allRange_iff, imp_eq_true, Nat.blt_eq,
    Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, ha0⟩, ha⟩, hb0⟩, hb⟩, hr0⟩, hleft⟩, hright⟩, hrow⟩, hcl⟩ := h
  -- `used` is `Rule.Used`
  have usedE {p q : ℕ} : (d.rule i).Used (d.toAge C) p q ↔ d.used C.k i p q = true := by
    simp only [Rule.Used, used, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_false_iff]
    constructor
    · rintro ⟨hp, hq, hg, hn⟩
      refine ⟨⟨⟨hp, hq⟩, hg⟩, ?_⟩
      rw [hconv _ hq]
      exact hn
    · rintro ⟨⟨⟨hp, hq⟩, hg⟩, hn⟩
      rw [hconv _ hq] at hn
      exact ⟨hp, hq, hg, hn⟩
  have hcv := hconv _ hc
  refine ⟨⟨by omega, by omega, fun hu => (hrow _ hu.1 _ hu.2.1 (usedE.mp hu)).1,
    fun hu => Nat.ne_of_beq_eq_false (hrow _ hu.1 _ hu.2.1 (usedE.mp hu)).2, ?_, hright, ?_⟩,
    hc, ha, hb⟩
  · change C.conv ((d.rule i).row 0 (C.conv (d.rule i).chord)) = _
    rw [← hcv, ← hconv _ hr0]; exact hleft
  · intro p₁ q₁ p₂ q₂ p₃ q₃ x e f u₁ u₂ u₃ hx he hf g₁ g₂ g₃ g₄ g₅
    have v₁ := usedE.mp u₁
    have v₂ := usedE.mp u₂
    have v₃ := usedE.mp u₃
    have hp₁ := u₁.1
    have hq₁ := u₁.2.1
    have hp₂ := u₂.1
    have hq₂ := u₂.2.1
    have hp₃ := u₃.1
    have hq₃ := u₃.2.1
    change p₁ < C.k at hp₁
    change q₁ < C.k at hq₁
    change p₂ < C.k at hp₂
    change q₂ < C.k at hq₂
    change p₃ < C.k at hp₃
    change q₃ < C.k at hq₃
    change x < C.k at hx
    change e < C.k at he
    change f < C.k at hf
    have hlt : idx C.k x e f < Nat.mul C.k (Nat.mul C.k C.k) := idx_lt hx he hf
    have e₀ := hcl _ hp₁ _ hq₁ v₁ _ hp₂ _ hq₂ v₂
    have hb := congrArg (fun z => Nat.testBit z
      (Nat.mul C.k (Nat.mul C.k C.k) * (p₃ * C.k + q₃) + idx C.k x e f)) e₀
    simp only [among, image, testBit_land] at hb
    simp only [testBit_fields hp₃ hq₃ hlt, force_eq, v₃, testBit_shell hx he hf,
      (testBit_cyl hx he hf).1, (testBit_cyl hx he hf).2.1, (testBit_cyl hx he hf).2.2,
      testBit_edge hx, testBit_edge he, testBit_edge hf] at hb
    change d.good C.k _ _ _ _ _ _ = true at g₁ g₂ g₃ g₄ g₅
    simp only [g₁, g₂, g₃, g₄, g₅, Bool.true_and] at hb
    exact hb

theorem rule_of_key (hconv : ∀ a < C.k, nth 0 d.conv a = C.conv a)
    (hr : ∀ i < d.rules.length, d.checkRule C.k i = true) {c a b : ℕ} (ha : a < C.k)
    (hb : b < C.k) (h : bit (d.keys C.k) (idx C.k c a b) = true) :
    ∃ P : Rule, P.IsOK (d.toAge C) ∧ P.chord = c ∧ P.left = a ∧ P.right = b := by
  rw [bit_eq] at h
  obtain ⟨e, he, hbit⟩ := testBit_lorL_iff h
  obtain ⟨i, hi, rfl⟩ : ∃ i < d.rules.length, nth [] d.rules i = e := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact ⟨i, hi, by rw [nth_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some]⟩
  obtain ⟨hP, h1, h2, h3⟩ := isOK_of_checkRule hconv (hr i hi)
  change (1 <<< _).testBit _ = true at hbit
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at hbit
  obtain ⟨e1, e2, e3⟩ := idx_inj h2 h3 ha hb (of_decide_eq_true hbit)
  exact ⟨_, hP, e1, e2, e3⟩

/-- A certificate that passes the checks gives a representation of the coded atom structure. -/
theorem exists_rep (hC : C.Lawful) (ha : d.checkAge C = true)
    (hr : ∀ i < d.rules.length, d.checkRule C.k i = true) (hc : d.checkCover C = true) :
    ∃ X : Type, Nonempty X ∧ Nonempty (C.Rep X) := by
  obtain ⟨hD, hconv⟩ := lawful_of_checkAge hC ha
  simp only [checkCover, allRange_iff, imp_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hc
  have ne {a : ℕ} (h : a ≠ 0) : Nat.beq a 0 = false := by
    cases e : Nat.beq a 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true e) h
  exact Quads.exists_rep hD fun c hc' a ha' b hb' hcyc ha0 hb0 =>
    rule_of_key hconv hr ha' hb' (hc c hc' a ha' b hb' ⟨⟨hcyc, ne ha0⟩, ne hb0⟩)

/-- The checks of the rules in batches: those from `lo` to `lo + m` and those below `lo`. -/
theorem checkRule_batch {k lo m : ℕ} (h : d.checkRules k lo m = true)
    (h' : ∀ i < lo, d.checkRule k i = true) : ∀ i < lo + m, d.checkRule k i = true := by
  intro i hi
  by_cases hl : i < lo
  · exact h' i hl
  · have := (allRange_iff.mp h) (i - lo) (by omega)
    rwa [show Nat.add lo (i - lo) = i by change lo + (i - lo) = i; omega] at this

theorem checkRule_zero {k : ℕ} : ∀ i < 0, d.checkRule k i = true :=
  fun _ h => absurd h (Nat.not_lt_zero _)

end Data

end Quads

namespace IntegralAtom

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is representable when a certificate of rules that keep
admitted quartets (`Quads.Data`) passes `Quads.Data.checkAge`, `Quads.Data.checkRule` for each of
its `nr` rules, and `Quads.Data.checkCover`. -/
theorem representable_of_quads {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))] (d : Quads.Data)
    (ha : d.checkAge (cycleCode g) = true) (nr : ℕ) (hn : Nat.beq d.rules.length nr = true)
    (hr : ∀ i < nr, d.checkRule (1 + s + 2 * n) i = true) (hc : d.checkCover (cycleCode g) = true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  obtain ⟨X, hX, hR⟩ :=
    Quads.Data.exists_rep (cycleCodeSound g).lawful ha (Nat.eq_of_beq_eq_true hn ▸ hr) hc
  exact (cycleCodeSound g).representable_iff.mpr ⟨X, hX, hR⟩

end IntegralAtom

end Cslib.RelationAlgebra
