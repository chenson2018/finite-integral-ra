/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.FastRefinement
import Mathlib.Tactic.IntervalCases

/-!
# Representations from finite patches

A representation on the natural numbers is built one step at a time: every step adds a finite
*patch* of new points to a finite network, so that a cycle on a pair of old points gets a
witness, and the limit of the networks is a representation. A local strategy
(`Solution.Theory.Strategy`) is the case of patches with a single point that are attached to the
pair itself. Here a patch may have several points, it may be attached to other pairs of points
than the one to witness, and the steps work with *fine atoms*, which carry more information than
the atoms of the algebra.

* The fine atoms are the numbers below `m`, with converses `conv`, the triangles that they may
  form `ok` (a coded atom structure that need only be lawful, as in
  `Solution.Theory.FastRefinement`), and the atom `proj e` of the algebra for each fine atom `e`.
  A network of fine atoms is moreover required to keep some demands witnessed at all times: when
  `hard c a b` holds, every pair labelled `c` has a witness whose two edges project to `a` and
  `b`. Such a network is `Patches.Table.IsNet`.
* A *patch* (`Patches.Tile`) is attached to an old pair `(x, y)` labelled by its `chord`. It has
  `n` new points with the labels `inside` among them, and the label from its new point `i` to an
  old point `v` is `row i p q`, where `p` and `q` are the labels from `x` and `y` to `v`.
  Whether the result is again a network, for every network, is a finite condition on the patch
  (`Patches.Tile.IsOK`): it involves at most two old points at a time, given by their labels
  from `x` and `y` and their label between them, and for the demands to keep witnessed on the
  new edges it may use a witness that the old network already has. A patch may also *skip* some
  pairs `(p, q)`, marked by the label `0` from its point `0` (`Patches.Tile.Uses`): it is then
  attached only where no old point has such a pair. This is used by patches that witness a cycle
  `(a, b)` and skip the pairs of the old points that would be witnesses: they are needed only
  when there is no witness yet (the witness bundles of $1120_{3013}$, for example).
* To witness a cycle `(a, b)` of the algebra on a pair `(x, y)` with the fine label `c`, a third
  point `t` with labels `p` from `x` and `q` to `y` is chosen among those that a table `allow`
  admits (`t = x` or a witness of a demand of `hard c`), and a *plan* attaches patches one after
  the other to pairs of the growing *frame*, which starts with `x`, `y`, `t`, until a point of
  the frame witnesses `(a, b)`; only the first patch of a plan, attached to `(x, y)` or `(y, x)`,
  may skip pairs, and only pairs of witnesses of `(a, b)`. The frame is a finite table that does
  not depend on the network, so whether the plans work is a finite check as well: the frame maps
  into the network (`Patches.Table.Emb`), and attaching the same patch to corresponding pairs
  keeps the map, because the labels of the new points are computed from the same labels.

The networks of the construction (`Patches.exists_rep_of_extensions`) are tables on the points
below some number, each extending the previous one: at every step the scheduled cycle on the
scheduled pair gets a witness, if it needs one, and the first patch, which has the chord `0`, is
attached to the point `0` so that the networks grow. Every cycle on every pair is scheduled
infinitely often, so the union of the networks, projected to the atoms of the algebra, is a
representation on the natural numbers.

The main results are `Patches.exists_rep` and `IntegralAtom.representable_of_patches`, whose
hypotheses are computations on lists and numbers (`Patches.Data`) that `decide +kernel` checks:
`Patches.Data.checkSpec`, `Patches.Data.checkTile` for every patch, and `Patches.Data.checkPlans`.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Patches

open RACert CycleCode FastRef

/-! ### Tables and their limit -/

/-- A finite table of labels on the points below `size`; the labels of other points do not
matter. -/
structure Table where
  /-- The number of points. -/
  size : ℕ
  /-- The label of a pair of points. -/
  lab : ℕ → ℕ → ℕ

namespace Table

/-- `T` extends `S`: it has the points of `S` with the same labels, and maybe more. -/
def Extends (S T : Table) : Prop :=
  S.size ≤ T.size ∧ ∀ i < S.size, ∀ j < S.size, T.lab i j = S.lab i j

theorem Extends.refl (S : Table) : S.Extends S := ⟨le_rfl, fun _ _ _ _ => rfl⟩

theorem Extends.trans {S T U : Table} (h : S.Extends T) (g : T.Extends U) : S.Extends U :=
  ⟨h.1.trans g.1, fun i hi j hj =>
    (g.2 i (hi.trans_le h.1) j (hj.trans_le h.1)).trans (h.2 i hi j hj)⟩

end Table

/-- A class of finite networks of a coded atom structure `C` in which every cycle on a pair of
points gets a witness in a larger network of the class gives a representation on the natural
numbers: the union of a chain of networks, in which every cycle on every pair comes up at some
step. -/
theorem exists_rep_of_extensions (C : CycleCode) (G : Table → Prop)
    (start : ∃ S, G S ∧ 0 < S.size) (net : ∀ {S}, G S → C.IsNet S.size S.lab)
    (ext : ∀ {S}, G S → ∀ i j a b : ℕ, ∃ T, G T ∧ S.size < T.size ∧ S.Extends T ∧
      (i < S.size → j < S.size → a < C.k → b < C.k → C.cyc a b (S.lab i j) = true →
        ∃ z < T.size, T.lab i z = a ∧ T.lab z j = b)) :
    Nonempty (C.Rep ℕ) := by
  classical
  obtain ⟨S, hS, hpos⟩ := start
  let step (n : ℕ) (V : {V : Table // G V}) : {W : Table // G W} :=
    let d := defectAt n
    have h := ext V.property d.1 d.2.1 d.2.2.1 d.2.2.2
    ⟨h.choose, h.choose_spec.1⟩
  let seq (n : ℕ) : {V : Table // G V} := Nat.rec ⟨S, hS⟩ step n
  have spec (n : ℕ) : (seq n).val.size < (seq (n + 1)).val.size ∧
      (seq n).val.Extends (seq (n + 1)).val ∧
      (let d := defectAt n
       d.1 < (seq n).val.size → d.2.1 < (seq n).val.size → d.2.2.1 < C.k → d.2.2.2 < C.k →
       C.cyc d.2.2.1 d.2.2.2 ((seq n).val.lab d.1 d.2.1) = true →
       ∃ z < (seq (n + 1)).val.size, (seq (n + 1)).val.lab d.1 z = d.2.2.1 ∧
         (seq (n + 1)).val.lab z d.2.1 = d.2.2.2) :=
    (ext (seq n).property _ _ _ _).choose_spec.2
  have tall (n : ℕ) : n < (seq n).val.size := by
    induction n with
    | zero => exact hpos
    | succ n ih => have h := (spec n).1; omega
  have mono {m n : ℕ} (h : m ≤ n) : (seq m).val.Extends (seq n).val := by
    induction n, h using Nat.le_induction with
    | base => exact Table.Extends.refl _
    | succ n _ ih => exact ih.trans (spec n).2.1
  let L (i j : ℕ) := (seq (max i j)).val.lab i j
  have agree {n i j : ℕ} (hi : i < (seq n).val.size) (hj : j < (seq n).val.size) :
      L i j = (seq n).val.lab i j := by
    have hi' := (le_max_left i j).trans_lt (tall (max i j))
    have hj' := (le_max_right i j).trans_lt (tall (max i j))
    rcases le_total (max i j) n with h | h
    · exact ((mono h).2 _ hi' _ hj').symm
    · exact (mono h).2 _ hi _ hj
  have lt_max {i j : ℕ} : i < (seq (max i j)).val.size ∧ j < (seq (max i j)).val.size :=
    ⟨(le_max_left i j).trans_lt (tall _), (le_max_right i j).trans_lt (tall _)⟩
  refine ⟨⟨L, fun x y => (net (seq (max x y)).property).lt lt_max.1 lt_max.2,
    fun x y => (net (seq (max x y)).property).eq_zero_iff lt_max.1 lt_max.2, fun x y z => ?_,
    fun x y a b ha hb h => ?_⟩⟩
  · let n := max (max x y) z
    have hx : x < (seq n).val.size := ((le_max_left x y).trans (le_max_left _ z)).trans_lt (tall n)
    have hy : y < (seq n).val.size := ((le_max_right x y).trans (le_max_left _ z)).trans_lt (tall n)
    have hz := (le_max_right (max x y) z).trans_lt (tall n)
    rw [agree hx hz, agree hz hy, agree hx hy]
    exact (net (seq n).property).cyc hx hy hz
  · let n := Nat.pair (Nat.pair (Nat.pair x y) (Nat.pair a b)) (max x y)
    have ge : max x y ≤ n := Nat.right_le_pair _ _
    have hx := ((le_max_left x y).trans ge).trans_lt (tall n)
    have hy := ((le_max_right x y).trans ge).trans_lt (tall n)
    have d : defectAt n = (x, y, a, b) := by simp [n, defectAt]
    have hit := (spec n).2.2
    dsimp only at hit
    rw [d] at hit
    dsimp only at hit
    obtain ⟨z, hz, h₁, h₂⟩ := hit hx hy ha hb ((agree hx hy) ▸ h)
    have up := (spec n).2.1.1
    exact ⟨z, (agree (n := n + 1) (hx.trans_le up) hz).trans h₁,
      (agree (n := n + 1) hz (hy.trans_le up)).trans h₂⟩

/-! ### Fine atoms and networks -/

/-- Fine atoms for a coded atom structure `base`: the numbers below `m`, with their converses,
the triangles that they may form (`ok a b c` for a triangle with the labels `a` from `x` to `z`,
`b` from `z` to `y` and `c` from `x` to `y`), the atoms of `base` that they stand for, and the
demands that a network keeps witnessed (`hard c a b`: every pair labelled `c` has a witness of the
pair of atoms `(a, b)` of `base`). -/
structure Spec where
  /-- The atom structure of the algebra. -/
  base : CycleCode
  /-- The number of fine atoms. -/
  m : ℕ
  /-- The converse of a fine atom. -/
  conv : ℕ → ℕ
  /-- The triangles of fine atoms that may occur. -/
  ok : ℕ → ℕ → ℕ → Bool
  /-- The atom of `base` of a fine atom. -/
  proj : ℕ → ℕ
  /-- The demands that are kept witnessed. -/
  hard : ℕ → ℕ → ℕ → Bool
  /-- The fine atoms `b` with `ok a b c`, as the bits of a number (see `Spec.Masks`). -/
  mid : ℕ → ℕ → ℕ
  /-- The fine atoms with the atom `b` of `base`, as the bits of a number. -/
  pmask : ℕ → ℕ

/-- `mid` and `pmask` are the masks that they stand for, on the fine atoms. They let the checks
of a patch test all fine atoms at once by an operation on numbers. -/
def Spec.Masks (D : Spec) : Prop :=
  (∀ a b c, a < D.m → b < D.m → c < D.m → (D.mid a c).testBit b = D.ok a b c) ∧
  ∀ h b, h < D.m → (D.pmask b).testBit h = decide (D.proj h = b)

/-- The laws of fine atoms: the triangles are closed under the symmetries of cycles, and project
to cycles of `base`, and the demands kept witnessed are closed under converse. -/
structure Spec.Lawful (D : Spec) : Prop where
  base : D.base.Lawful
  pos : 0 < D.m
  conv_lt {a : ℕ} : a < D.m → D.conv a < D.m
  conv_conv {a : ℕ} : a < D.m → D.conv (D.conv a) = a
  conv_eq_zero {a : ℕ} : a < D.m → (D.conv a = 0 ↔ a = 0)
  ok_zero : D.ok 0 0 0 = true
  ok_rotate {a b c : ℕ} : a < D.m → b < D.m → c < D.m → D.ok a b c = true →
    D.ok b (D.conv c) (D.conv a) = true
  ok_reverse {a b c : ℕ} : a < D.m → b < D.m → c < D.m → D.ok a b c = true →
    D.ok (D.conv b) (D.conv a) (D.conv c) = true
  proj_lt {a : ℕ} : a < D.m → D.proj a < D.base.k
  proj_eq_zero {a : ℕ} : a < D.m → (D.proj a = 0 ↔ a = 0)
  proj_conv {a : ℕ} : a < D.m → D.proj (D.conv a) = D.base.conv (D.proj a)
  proj_cyc {a b c : ℕ} : a < D.m → b < D.m → c < D.m → D.ok a b c = true →
    D.base.cyc (D.proj a) (D.proj b) (D.proj c) = true
  hard_conv {c a b : ℕ} : c < D.m → a < D.base.k → b < D.base.k → D.hard c a b = true →
    D.hard (D.conv c) (D.base.conv b) (D.base.conv a) = true
  hard_zero {a b : ℕ} : a < D.base.k → b < D.base.k → D.hard 0 a b = false

namespace Table

/-- A network of fine atoms on the points of a table, which keeps the demands of `hard`
witnessed. -/
structure IsNet (D : Spec) (S : Table) : Prop where
  lt {i j : ℕ} : i < S.size → j < S.size → S.lab i j < D.m
  eq_zero_iff {i j : ℕ} : i < S.size → j < S.size → (S.lab i j = 0 ↔ i = j)
  conv {i j : ℕ} : i < S.size → j < S.size → S.lab j i = D.conv (S.lab i j)
  ok {i j l : ℕ} : i < S.size → j < S.size → l < S.size →
    D.ok (S.lab i j) (S.lab j l) (S.lab i l) = true
  supply {i j a b : ℕ} : i < S.size → j < S.size → a < D.base.k → b < D.base.k →
    D.hard (S.lab i j) a b = true → ∃ t < S.size, D.proj (S.lab i t) = a ∧ D.proj (S.lab t j) = b

/-- The table of the atoms of `D.base` of a table of fine atoms. -/
def stage (D : Spec) (S : Table) : Table := ⟨S.size, fun i j => D.proj (S.lab i j)⟩

theorem IsNet.stage {D : Spec} (hD : D.Lawful) {S : Table} (h : S.IsNet D) :
    D.base.IsNet (S.stage D).size (S.stage D).lab where
  lt hi hj := hD.proj_lt (h.lt hi hj)
  eq_zero_iff hi hj := (hD.proj_eq_zero (h.lt hi hj)).trans (h.eq_zero_iff hi hj)
  cyc hx hy hz := hD.proj_cyc (h.lt hx hz) (h.lt hz hy) (h.lt hx hy) (h.ok hx hz hy)

/-- The network with a single point. -/
def one : Table := ⟨1, fun _ _ => 0⟩

theorem isNet_one {D : Spec} (hD : D.Lawful) : one.IsNet D where
  lt _ _ := hD.pos
  eq_zero_iff hi hj := by simp only [one, Nat.lt_one_iff] at hi hj; simp [one, hi, hj]
  conv _ _ := ((hD.conv_eq_zero hD.pos).mpr rfl).symm
  ok _ _ _ := hD.ok_zero
  supply _ _ ha hb h := by
    simp only [one] at h
    rw [hD.hard_zero ha hb] at h
    contradiction

end Table

/-! ### Patches -/

/-- A patch: `n` new points attached to a pair `(x, y)` labelled `chord`, with the labels `inside`
among them, and the label `row i p q` from the new point `i` to an old point whose labels from
`x` and `y` are `p` and `q`. -/
structure Tile where
  /-- The number of new points. -/
  n : ℕ
  /-- The label of the pair to which the patch is attached. -/
  chord : ℕ
  /-- The labels among the new points. -/
  inside : ℕ → ℕ → ℕ
  /-- The labels from the new points to the old points. -/
  row : ℕ → ℕ → ℕ → ℕ

namespace Tile

variable (D : Spec) (T : Tile)

/-- The patch is used at an old point with the labels `p` and `q` from `x` and `y`: the pair occurs
(`ok chord q p`), and the label from the new point `0` to such a point is not `0`. A patch skips
the pairs that occur but have the label `0`: it may be attached only to a pair at which no old
point has a skipped pair. -/
def Uses (p q : ℕ) : Prop := D.ok T.chord q p = true ∧ T.row 0 p q ≠ 0

/-- A witness of the demand `(a, b)` on the edge from the new point `i` to an old point with the
labels `p` and `q` from `x` and `y`: a new point, `x`, `y`, or an old witness `w` of a demand
kept on the pair `(x, v)` or `(y, v)`, in which case every possible label from `i` to `w`, given
by the labels `U`, `V` from `x`, `y` to `w` and `H` from `w` to `v`, must project to `a`. -/
def HasSide (i p q a b : ℕ) : Prop :=
  (∃ j < T.n, D.proj (T.inside i j) = a ∧ D.proj (T.row j p q) = b) ∨
  (D.proj (T.row i 0 (D.conv T.chord)) = a ∧ D.proj p = b) ∨
  (D.proj (T.row i T.chord 0) = a ∧ D.proj q = b) ∨
  (∃ g < D.base.k, D.hard p g b = true ∧ ∀ U < D.m, ∀ V < D.m, ∀ H < D.m,
    T.Uses D U V → D.ok U H p = true → D.ok V H q = true → D.proj U = g →
      D.proj H = b → D.proj (T.row i U V) = a) ∨
  (∃ g < D.base.k, D.hard q g b = true ∧ ∀ U < D.m, ∀ V < D.m, ∀ H < D.m,
    T.Uses D U V → D.ok U H p = true → D.ok V H q = true → D.proj V = g →
      D.proj H = b → D.proj (T.row i U V) = a)

/-- The conditions under which attaching the patch to a network at which it skips no pair gives a
network. They concern the pairs `(p, q)` of labels from `x` and `y` that it uses
(`Tile.Uses`). -/
structure IsOK : Prop where
  inside_lt {i j : ℕ} : i < T.n → j < T.n → T.inside i j < D.m
  inside_eq_zero {i j : ℕ} : i < T.n → j < T.n → (T.inside i j = 0 ↔ i = j)
  inside_conv {i j : ℕ} : i < T.n → j < T.n → T.inside j i = D.conv (T.inside i j)
  inside_ok {i j l : ℕ} : i < T.n → j < T.n → l < T.n →
    D.ok (T.inside i j) (T.inside j l) (T.inside i l) = true
  inside_supply {i j a b : ℕ} : i < T.n → j < T.n → a < D.base.k → b < D.base.k →
    D.hard (T.inside i j) a b = true →
      (∃ l < T.n, D.proj (T.inside i l) = a ∧ D.proj (T.inside l j) = b) ∨
      (D.proj (T.row i 0 (D.conv T.chord)) = a ∧
        D.proj (D.conv (T.row j 0 (D.conv T.chord))) = b) ∨
      (D.proj (T.row i T.chord 0) = a ∧ D.proj (D.conv (T.row j T.chord 0)) = b)
  row_lt {i p q : ℕ} : i < T.n → p < D.m → q < D.m → T.Uses D p q →
    T.row i p q < D.m
  row_ne_zero {i p q : ℕ} : i < T.n → p < D.m → q < D.m → T.Uses D p q →
    T.row i p q ≠ 0
  inside_row {i j p q : ℕ} : i < T.n → j < T.n → p < D.m → q < D.m →
    T.Uses D p q → D.ok (T.inside i j) (T.row j p q) (T.row i p q) = true
  row_row {i p q u v h : ℕ} : i < T.n → p < D.m → q < D.m → u < D.m → v < D.m → h < D.m →
    T.Uses D p q → T.Uses D u v → D.ok p h u = true →
      D.ok q h v = true → D.ok (T.row i p q) h (T.row i u v) = true
  row_supply {i p q a b : ℕ} : i < T.n → p < D.m → q < D.m → a < D.base.k → b < D.base.k →
    T.Uses D p q → D.hard (T.row i p q) a b = true → T.HasSide D i p q a b

end Tile

namespace Table

/-- The table with the patch `T` attached to the pair `(x, y)`; the new points come after the
old ones. -/
def insert (D : Spec) (T : Tile) (S : Table) (x y : ℕ) : Table where
  size := S.size + T.n
  lab i j :=
    if i < S.size then
      if j < S.size then S.lab i j else D.conv (T.row (j - S.size) (S.lab x i) (S.lab y i))
    else if j < S.size then T.row (i - S.size) (S.lab x j) (S.lab y j)
    else T.inside (i - S.size) (j - S.size)

variable {D : Spec} {T : Tile} {S : Table} {x y : ℕ}

theorem extends_insert : S.Extends (S.insert D T x y) :=
  ⟨Nat.le_add_right _ _, fun i hi j hj => by simp [insert, hi, hj]⟩

theorem insert_lab_oo {i j : ℕ} (hi : i < S.size) (hj : j < S.size) :
    (S.insert D T x y).lab i j = S.lab i j := by simp [insert, hi, hj]

theorem insert_lab_no {i j : ℕ} (hi : ¬i < S.size) (hj : j < S.size) :
    (S.insert D T x y).lab i j = T.row (i - S.size) (S.lab x j) (S.lab y j) := by
  simp [insert, hi, hj]

theorem insert_lab_on {i j : ℕ} (hi : i < S.size) (hj : ¬j < S.size) :
    (S.insert D T x y).lab i j = D.conv (T.row (j - S.size) (S.lab x i) (S.lab y i)) := by
  simp [insert, hi, hj]

theorem insert_lab_nn {i j : ℕ} (hi : ¬i < S.size) (hj : ¬j < S.size) :
    (S.insert D T x y).lab i j = T.inside (i - S.size) (j - S.size) := by
  simp [insert, hi, hj]

section Insert

variable (hD : D.Lawful) (hT : T.IsOK D) (hS : S.IsNet D) (hx : x < S.size) (hy : y < S.size)
  (hc : S.lab x y = T.chord) (hu : ∀ v < S.size, T.row 0 (S.lab x v) (S.lab y v) ≠ 0)
include hD hT hS hx hy hc hu

/-- Attaching a patch that satisfies `Tile.IsOK` to a network gives a network. -/
theorem IsNet.insert : (S.insert D T x y).IsNet D := by
  set s := S.size
  set f := (S.insert D T x y).lab
  have hsize : (S.insert D T x y).size = s + T.n := rfl
  -- the labels of the four kinds of pairs
  have oo {i j : ℕ} (hi : i < s) (hj : j < s) : f i j = S.lab i j := insert_lab_oo hi hj
  have no {i j : ℕ} (hi : ¬i < s) (hj : j < s) : f i j = T.row (i - s) (S.lab x j) (S.lab y j) :=
    insert_lab_no hi hj
  have on {i j : ℕ} (hi : i < s) (hj : ¬j < s) :
      f i j = D.conv (T.row (j - s) (S.lab x i) (S.lab y i)) := insert_lab_on hi hj
  have nn {i j : ℕ} (hi : ¬i < s) (hj : ¬j < s) : f i j = T.inside (i - s) (j - s) :=
    insert_lab_nn hi hj
  have hm {i : ℕ} (hi : i < s + T.n) (hi' : ¬i < s) : i - s < T.n := by omega
  have prof {v : ℕ} (hv : v < s) : T.Uses D (S.lab x v) (S.lab y v) :=
    ⟨hc ▸ hS.ok hx hy hv, hu v hv⟩
  have px {v : ℕ} (hv : v < s) := hS.lt hx hv
  have py {v : ℕ} (hv : v < s) := hS.lt hy hv
  have lt {i j : ℕ} (hi : i < s + T.n) (hj : j < s + T.n) : f i j < D.m := by
    by_cases hi' : i < s <;> by_cases hj' : j < s
    · rw [oo hi' hj']; exact hS.lt hi' hj'
    · rw [on hi' hj']
      exact hD.conv_lt (hT.row_lt (hm hj hj') (px hi') (py hi') (prof hi'))
    · rw [no hi' hj']; exact hT.row_lt (hm hi hi') (px hj') (py hj') (prof hj')
    · rw [nn hi' hj']; exact hT.inside_lt (hm hi hi') (hm hj hj')
  have conv {i j : ℕ} (hi : i < s + T.n) (hj : j < s + T.n) : f j i = D.conv (f i j) := by
    by_cases hi' : i < s <;> by_cases hj' : j < s
    · rw [oo hj' hi', oo hi' hj']; exact hS.conv hi' hj'
    · rw [no hj' hi', on hi' hj',
        hD.conv_conv (hT.row_lt (hm hj hj') (px hi') (py hi') (prof hi'))]
    · rw [on hj' hi', no hi' hj']
    · rw [nn hj' hi', nn hi' hj']; exact hT.inside_conv (hm hi hi') (hm hj hj')
  have rot {u v w : ℕ} (hu : u < s + T.n) (hv : v < s + T.n) (hw : w < s + T.n)
      (h : D.ok (f u v) (f v w) (f u w) = true) : D.ok (f v w) (f w u) (f v u) = true := by
    rw [conv hu hw, conv hu hv]; exact hD.ok_rotate (lt hu hv) (lt hv hw) (lt hu hw) h
  -- the triangles with one new point and two old points, and with two new points
  have one {i u v : ℕ} (hi : i < s + T.n) (hi' : ¬i < s) (hu : u < s) (hv : v < s) :
      D.ok (f i u) (f u v) (f i v) = true := by
    rw [no hi' hu, oo hu hv, no hi' hv]
    exact hT.row_row (hm hi hi') (px hu) (py hu) (px hv) (py hv) (hS.lt hu hv) (prof hu) (prof hv)
      (hS.ok hx hu hv) (hS.ok hy hu hv)
  have two {i j v : ℕ} (hi : i < s + T.n) (hi' : ¬i < s) (hj : j < s + T.n) (hj' : ¬j < s)
      (hv : v < s) : D.ok (f i j) (f j v) (f i v) = true := by
    rw [nn hi' hj', no hj' hv, no hi' hv]
    exact hT.inside_row (hm hi hi') (hm hj hj') (px hv) (py hv) (prof hv)
  have self {v : ℕ} (hv : v < s) : S.lab v v = 0 := (hS.eq_zero_iff hv hv).mpr rfl
  have atx {i : ℕ} (hi' : ¬i < s) : f i x = T.row (i - s) 0 (D.conv T.chord) := by
    rw [no hi' hx, self hx, hS.conv hx hy, hc]
  have aty {i : ℕ} (hi' : ¬i < s) : f i y = T.row (i - s) T.chord 0 := by
    rw [no hi' hy, self hy, hc]
  -- the demands on an edge from a new point to an old point
  have side {i z a b : ℕ} (hi : i < s + T.n) (hi' : ¬i < s) (hz : z < s) (ha : a < D.base.k)
      (hb : b < D.base.k) (h : D.hard (f i z) a b = true) :
      ∃ t < s + T.n, D.proj (f i t) = a ∧ D.proj (f t z) = b := by
    rw [no hi' hz] at h
    rcases hT.row_supply (hm hi hi') (px hz) (py hz) ha hb (prof hz) h with
      ⟨j, hj, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨g, hg, hh, hw⟩ | ⟨g, hg, hh, hw⟩
    · refine ⟨s + j, by omega, ?_, ?_⟩
      · rw [nn hi' (by omega), Nat.add_sub_cancel_left]; exact h₁
      · rw [no (by omega) hz, Nat.add_sub_cancel_left]; exact h₂
    · exact ⟨x, by omega, by rw [atx hi']; exact h₁, by rw [oo hx hz]; exact h₂⟩
    · exact ⟨y, by omega, by rw [aty hi']; exact h₁, by rw [oo hy hz]; exact h₂⟩
    · obtain ⟨w, hw', h₁, h₂⟩ := hS.supply hx hz hg hb hh
      refine ⟨w, by omega, ?_, by rw [oo hw' hz]; exact h₂⟩
      rw [no hi' hw']
      exact hw _ (px hw') _ (py hw') _ (hS.lt hw' hz) (prof hw') (hS.ok hx hw' hz)
        (hS.ok hy hw' hz) h₁ h₂
    · obtain ⟨w, hw', h₁, h₂⟩ := hS.supply hy hz hg hb hh
      refine ⟨w, by omega, ?_, by rw [oo hw' hz]; exact h₂⟩
      rw [no hi' hw']
      exact hw _ (px hw') _ (py hw') _ (hS.lt hw' hz) (prof hw') (hS.ok hx hw' hz)
        (hS.ok hy hw' hz) h₁ h₂
  refine ⟨lt, fun {i j} hi hj => ?_, conv, fun {i j l} hi hj hl => ?_,
    fun {i j a b} hi hj ha hb h => ?_⟩
  · -- labels `0`
    change f i j = 0 ↔ i = j
    by_cases hi' : i < s <;> by_cases hj' : j < s
    · rw [oo hi' hj']; exact hS.eq_zero_iff hi' hj'
    · rw [on hi' hj', hD.conv_eq_zero (hT.row_lt (hm hj hj') (px hi') (py hi') (prof hi'))]
      exact iff_of_false (hT.row_ne_zero (hm hj hj') (px hi') (py hi') (prof hi')) (by omega)
    · rw [no hi' hj']
      exact iff_of_false (hT.row_ne_zero (hm hi hi') (px hj') (py hj') (prof hj')) (by omega)
    · rw [nn hi' hj', hT.inside_eq_zero (hm hi hi') (hm hj hj')]; omega
  · -- triangles
    change D.ok (f i j) (f j l) (f i l) = true
    by_cases hi' : i < s <;> by_cases hj' : j < s <;> by_cases hl' : l < s
    · rw [oo hi' hj', oo hj' hl', oo hi' hl']; exact hS.ok hi' hj' hl'
    · exact rot hl hi hj (one hl hl' hi' hj')
    · exact rot hl hi hj (rot hj hl hi (one hj hj' hl' hi'))
    · exact rot hl hi hj (rot hj hl hi (two hj hj' hl hl' hi'))
    · exact one hi hi' hj' hl'
    · exact rot hl hi hj (two hl hl' hi hi' hj')
    · exact two hi hi' hj hj' hl'
    · rw [nn hi' hj', nn hj' hl', nn hi' hl']
      exact hT.inside_ok (hm hi hi') (hm hj hj') (hm hl hl')
  · -- demands kept witnessed
    change D.hard (f i j) a b = true at h
    change ∃ t < s + T.n, D.proj (f i t) = a ∧ D.proj (f t j) = b
    by_cases hi' : i < s <;> by_cases hj' : j < s
    · rw [oo hi' hj'] at h
      obtain ⟨t, ht, h₁, h₂⟩ := hS.supply hi' hj' ha hb h
      exact ⟨t, by omega, by rw [oo hi' ht]; exact h₁, by rw [oo ht hj']; exact h₂⟩
    · have hl := lt hj hi
      have h' := hD.hard_conv (lt hi hj) ha hb h
      rw [← conv hi hj] at h'
      obtain ⟨t, ht, h₁, h₂⟩ :=
        side hj hj' hi' (hD.base.conv_lt hb) (hD.base.conv_lt ha) h'
      refine ⟨t, ht, ?_, ?_⟩
      · rw [conv ht hi, hD.proj_conv (lt ht hi), h₂, hD.base.conv_conv ha]
      · rw [conv hj ht, hD.proj_conv (lt hj ht), h₁, hD.base.conv_conv hb]
    · exact side hi hi' hj' ha hb h
    · rw [nn hi' hj'] at h
      rcases hT.inside_supply (hm hi hi') (hm hj hj') ha hb h with
        ⟨l, hl, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · refine ⟨s + l, by omega, ?_, ?_⟩
        · rw [nn hi' (by omega), Nat.add_sub_cancel_left]; exact h₁
        · rw [nn (by omega) hj', Nat.add_sub_cancel_left]; exact h₂
      · refine ⟨x, by omega, by rw [atx hi']; exact h₁, ?_⟩
        rw [conv hj (by omega), atx hj']; exact h₂
      · refine ⟨y, by omega, by rw [aty hi']; exact h₁, ?_⟩
        rw [conv hj (by omega), aty hj']; exact h₂

end Insert

/-- `f` maps the points of `F` to points of `H` with the same labels. -/
def Emb (F H : Table) (f : ℕ → ℕ) : Prop :=
  ∀ i < F.size, f i < H.size ∧ ∀ j < F.size, H.lab (f i) (f j) = F.lab i j

/-- The embedding `f` extended by the new points of a patch. -/
def Emb.lift (F H : Table) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < F.size then f i else i - F.size + H.size

/-- Attaching the same patch to corresponding pairs preserves an embedding. -/
theorem Emb.insert {F H : Table} {f : ℕ → ℕ} (he : F.Emb H f) (hx : x < F.size)
    (hy : y < F.size) :
    (F.insert D T x y).Emb (H.insert D T (f x) (f y)) (Emb.lift F H f) := by
  intro i hi
  change i < F.size + T.n at hi
  have lx {j : ℕ} (hj : j < F.size) : H.lab (f x) (f j) = F.lab x j := (he x hx).2 j hj
  have ly {j : ℕ} (hj : j < F.size) : H.lab (f y) (f j) = F.lab y j := (he y hy).2 j hj
  have hl {i : ℕ} (hi : i < F.size) : Emb.lift F H f i = f i := by simp [Emb.lift, hi]
  have hr {i : ℕ} (hi : ¬i < F.size) : Emb.lift F H f i = i - F.size + H.size := by
    simp [Emb.lift, hi]
  have hH {i : ℕ} (hi : ¬i < F.size) : ¬i - F.size + H.size < H.size := by omega
  have hs {i : ℕ} (hi : ¬i < F.size) : i - F.size + H.size - H.size = i - F.size := by omega
  by_cases hi' : i < F.size
  · have hf := (he i hi').1
    refine ⟨by rw [hl hi']; change f i < H.size + T.n; omega, fun j hj => ?_⟩
    change j < F.size + T.n at hj
    rw [hl hi']
    by_cases hj' : j < F.size
    · rw [hl hj', insert_lab_oo hf (he j hj').1, insert_lab_oo hi' hj', (he i hi').2 j hj']
    · rw [hr hj', insert_lab_on hf (hH hj'), insert_lab_on hi' hj', hs hj', lx hi', ly hi']
  · refine ⟨by rw [hr hi']; change _ < H.size + T.n; omega, fun j hj => ?_⟩
    change j < F.size + T.n at hj
    rw [hr hi']
    by_cases hj' : j < F.size
    · have hf := (he j hj').1
      rw [hl hj', insert_lab_no (hH hi') hf, insert_lab_no hi' hj', hs hi', lx hj', ly hj']
    · rw [hr hj', insert_lab_nn (hH hi') (hH hj'), insert_lab_nn hi' hj', hs hi', hs hj']

end Table

/-! ### Fields -/

/-- `2 ^ m - 1`, computed by the kernel's functions on numbers. -/
noncomputable def fmask (m : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 m) 1

theorem fmask_eq (m : ℕ) : fmask m = 2 ^ m - 1 := by
  change (1 <<< m) - 1 = _
  rw [Nat.shiftLeft_eq, Nat.one_mul]

/-- The numbers `f u v` for `u, v < m`, cut to `m` bits, in the fields `u * m + v` of `m` bits of
one number: a test of all pairs `(u, v)` at once is one operation on such numbers. -/
noncomputable def fields (m : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  cat m (fmask m) (fun j => f (Nat.div j m) (Nat.mod j m)) (Nat.mul m m)

theorem testBit_fields {m : ℕ} {f : ℕ → ℕ → ℕ} {u v b : ℕ} (hu : u < m) (hv : v < m)
    (hb : b < m) : (fields m f).testBit (m * (u * m + v) + b) = (f u v).testBit b := by
  have hj : u * m + v < m * m := by
    have : (u + 1) * m ≤ m * m := Nat.mul_le_mul_right m hu
    rw [Nat.succ_mul] at this
    omega
  have hd : (u * m + v) / m = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hv, Nat.zero_add]
  have hm : (u * m + v) % m = v := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  unfold fields
  rw [testBit_cat (fmask_eq m) _ _ hb]
  change (decide (u * m + v < m * m) && (f ((u * m + v) / m) ((u * m + v) % m)).testBit b) = _
  rw [hd, hm, decide_eq_true hj, Bool.true_and]

theorem testBit_fmask {m b : ℕ} (hb : b < m) : (fmask m).testBit b = true := by
  rw [fmask_eq, Nat.testBit_two_pow_sub_one, decide_eq_true hb]

/-! ### The checks of a patch -/

namespace Tile

variable (D : Spec) (T : Tile)

/-- `Uses` as a computation. -/
noncomputable def uses (p q : ℕ) : Bool := D.ok T.chord q p && !Nat.beq (T.row 0 p q) 0

/-- For each pair `(U, V)` of labels from `x` and `y` to an old witness, the labels `H` from it to
an old point with the labels `p`, `q` that give the atom `b`, as fields. -/
noncomputable def oldLabels (p q b : ℕ) : ℕ :=
  Nat.land (Nat.land (fields D.m fun U _ => D.mid U p) (fields D.m fun _ V => D.mid V q))
    (fields D.m fun _ _ => D.pmask b)

/-- The pairs `(U, V)` that the patch uses, as full fields. -/
noncomputable def usedF : ℕ :=
  fields D.m fun U V => Bool.rec (motive := fun _ => ℕ) 0 (fmask D.m) (T.uses D U V)

/-- The pairs `(U, V)` with the atom `g` at `U` (`first`) or `V`, as full fields. -/
noncomputable def atomF (first : Bool) (g : ℕ) : ℕ :=
  fields D.m fun U V => Bool.rec (motive := fun _ => ℕ) 0 (fmask D.m)
    (Nat.beq (D.proj (Bool.rec (motive := fun _ => ℕ) V U first)) g)

/-- The pairs `(U, V)` at which the new point `i` does not get the atom `a`, as full fields. -/
noncomputable def otherF (i a : ℕ) : ℕ :=
  fields D.m fun U V => Bool.rec (motive := fun _ => ℕ) (fmask D.m) 0
    (Nat.beq (D.proj (T.row i U V)) a)

/-- The pairs `(U, V)` used by the patch, with the atom `g` at `U` (`first`) or `V`, at which the
new point `i` does not get the atom `a`, as full fields. -/
noncomputable def wrong (i g a : ℕ) (first : Bool) : ℕ :=
  Nat.land (Nat.land (T.usedF D) (atomF D first g)) (T.otherF D i a)

/-- For the labels `p`, `q` of an old point, the labels `h` to another old point with the labels
`u`, `v`, as fields. -/
noncomputable def between (p q : ℕ) : ℕ :=
  Nat.land (fields D.m fun u _ => D.mid p u) (fields D.m fun _ v => D.mid q v)

/-- For the label `r` of the new point `i` to an old point, the labels `h` that are allowed to
another old point with the labels `u`, `v`, as fields (all labels if the patch skips them). -/
noncomputable def allowed (i r : ℕ) : ℕ :=
  fields D.m fun u v => Bool.rec (motive := fun _ => ℕ) (fmask D.m)
    (force (T.row i u v) fun r' => D.mid r r') (T.uses D u v)

/-- `HasSide` as a computation; an old witness is tested for all its labels at once, with the
fields `oldLabels` and `wrong`. -/
noncomputable def sideWit (i p q a b : ℕ) : Bool :=
  (anyRange T.n fun j => Nat.beq (D.proj (T.inside i j)) a && Nat.beq (D.proj (T.row j p q)) b) ||
  (Nat.beq (D.proj (T.row i 0 (D.conv T.chord))) a && Nat.beq (D.proj p) b) ||
  (Nat.beq (D.proj (T.row i T.chord 0)) a && Nat.beq (D.proj q) b) ||
  (anyRange D.base.k fun g => D.hard p g b &&
    Nat.beq (Nat.land (oldLabels D p q b) (T.wrong D i g a true)) 0) ||
  (anyRange D.base.k fun g => D.hard q g b &&
    Nat.beq (Nat.land (oldLabels D p q b) (T.wrong D i g a false)) 0)

/-- A witness of the demand `(a, b)` on the edge between the new points `i` and `j`: a new point,
`x` or `y`. -/
noncomputable def pairWit (i j a b : ℕ) : Bool :=
  (anyRange T.n fun l => Nat.beq (D.proj (T.inside i l)) a && Nat.beq (D.proj (T.inside l j)) b) ||
  (Nat.beq (D.proj (T.row i 0 (D.conv T.chord))) a &&
    Nat.beq (D.proj (D.conv (T.row j 0 (D.conv T.chord)))) b) ||
  (Nat.beq (D.proj (T.row i T.chord 0)) a && Nat.beq (D.proj (D.conv (T.row j T.chord 0))) b)

/-- `IsOK` as a computation. The condition on two old points with the labels `(p, q)` and `(u, v)`
from `x` and `y` is checked for all `(u, v)` and all labels `h` between them at once, by one
comparison of the fields `between` and `allowed`. -/
noncomputable def check : Bool :=
  (allRange T.n fun i => allRange T.n fun j =>
    Nat.blt (T.inside i j) D.m && (Nat.beq (T.inside i j) 0 == Nat.beq i j) &&
      Nat.beq (T.inside j i) (D.conv (T.inside i j)) &&
      (allRange T.n fun l => D.ok (T.inside i j) (T.inside j l) (T.inside i l)) &&
      allRange D.base.k fun a => allRange D.base.k fun b =>
        imp (D.hard (T.inside i j) a b) (T.pairWit D i j a b)) &&
  allRange T.n fun i => allRange D.m fun p => allRange D.m fun q => imp (T.uses D p q) <|
    force (T.row i p q) fun r =>
    Nat.blt r D.m && !Nat.beq r 0 &&
      (allRange T.n fun j => D.ok (T.inside i j) (T.row j p q) r) &&
      (allRange D.base.k fun a => allRange D.base.k fun b =>
        imp (D.hard r a b) (T.sideWit D i p q a b)) &&
      Nat.beq (Nat.land (between D p q) (T.allowed D i r)) (between D p q)

variable {D T}

theorem uses_iff {p q : ℕ} : T.uses D p q = true ↔ T.Uses D p q := by
  change (D.ok T.chord q p && !Nat.beq (T.row 0 p q) 0) = true ↔ _
  rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  rfl

theorem hasSide_of_sideWit (hM : D.Masks) {i p q a b : ℕ} (hp : p < D.m) (hq : q < D.m)
    (h : T.sideWit D i p q a b = true) : T.HasSide D i p q a b := by
  -- the condition on an old witness with the labels `U`, `V` and `H`
  have old {g : ℕ} {first : Bool}
      (hz : Nat.land (oldLabels D p q b) (T.wrong D i g a first) = 0)
      {U V H : ℕ} (hU : U < D.m) (hV : V < D.m) (hH : H < D.m) (h₁ : T.Uses D U V)
      (h₂ : D.ok U H p = true) (h₃ : D.ok V H q = true)
      (h₄ : D.proj (Bool.rec (motive := fun _ => ℕ) V U first) = g) (h₅ : D.proj H = b) :
      D.proj (T.row i U V) = a := by
    by_contra hne
    have hz' := congrArg (fun x => Nat.testBit x (D.m * (U * D.m + V) + H)) hz
    change ((((fields D.m fun U _ => D.mid U p) &&& (fields D.m fun _ V => D.mid V q)) &&&
      (fields D.m fun _ _ => D.pmask b)) &&& ((T.usedF D &&& atomF D first g) &&&
        T.otherF D i a)).testBit _ = _ at hz'
    simp only [usedF, atomF, otherF, Nat.testBit_and] at hz'
    rw [testBit_fields hU hV hH, testBit_fields hU hV hH, testBit_fields hU hV hH,
      testBit_fields hU hV hH, testBit_fields hU hV hH, testBit_fields hU hV hH,
      hM.1 _ _ _ hU hH hp, hM.1 _ _ _ hV hH hq, hM.2 _ _ hH, h₂, h₃, h₅,
      (uses_iff.mpr h₁), h₄, Nat.beq_refl, Nat.zero_testBit] at hz'
    have : Nat.beq (D.proj (T.row i U V)) a = false := by
      cases e : Nat.beq (D.proj (T.row i U V)) a
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) hne
    rw [this] at hz'
    simp [testBit_fmask hH] at hz'
  simp only [sideWit, Bool.or_eq_true, Bool.and_eq_true, anyRange_iff, Nat.beq_eq] at h
  rcases h with (((h | h) | h) | ⟨g, hg, hh, hz⟩) | ⟨g, hg, hh, hz⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg, hh, fun U hU V hV H hH h₁ h₂ h₃ h₄ h₅ =>
      old (first := true) hz hU hV hH h₁ h₂ h₃ h₄ h₅⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨g, hg, hh, fun U hU V hV H hH h₁ h₂ h₃ h₄ h₅ =>
      old (first := false) hz hU hV hH h₁ h₂ h₃ h₄ h₅⟩)))

theorem isOK_of_check (hM : D.Masks) (h : T.check D = true) : T.IsOK D := by
  simp only [check, force_eq, Bool.and_eq_true, allRange_iff, imp_eq_true, Nat.blt_eq, Nat.beq_eq,
    beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨h₁, h₂⟩ := h
  refine
    { inside_lt := fun hi hj => (h₁ _ hi _ hj).1.1.1.1
      inside_eq_zero := fun {i j} hi hj => by
        rw [← Nat.beq_eq, (h₁ _ hi _ hj).1.1.1.2, Nat.beq_eq]
      inside_conv := fun hi hj => (h₁ _ hi _ hj).1.1.2
      inside_ok := fun hi hj hl => (h₁ _ hi _ hj).1.2 _ hl
      inside_supply := fun {i j a b} hi hj ha hb hh => ?_
      row_lt := fun hi hp hq hc => (h₂ _ hi _ hp _ hq (uses_iff.mpr hc)).1.1.1.1
      row_ne_zero := fun hi hp hq hc =>
        Nat.ne_of_beq_eq_false (h₂ _ hi _ hp _ hq (uses_iff.mpr hc)).1.1.1.2
      inside_row := fun hi hj hp hq hc => (h₂ _ hi _ hp _ hq (uses_iff.mpr hc)).1.1.2 _ hj
      row_row := fun {i p q u v h} hi hp hq hu hv hh hc hc' h₃ h₄ => by
        have e := (h₂ _ hi _ hp _ hq (uses_iff.mpr hc)).2
        have hr := (h₂ _ hi _ hp _ hq (uses_iff.mpr hc)).1.1.1.1
        have hr' := (h₂ _ hi _ hu _ hv (uses_iff.mpr hc')).1.1.1.1
        have hb := congrArg (fun x => Nat.testBit x (D.m * (u * D.m + v) + h)) e
        simp only [between, allowed] at hb
        change (((fields D.m fun u _ => D.mid p u) &&& (fields D.m fun _ v => D.mid q v)) &&&
          _).testBit _ = ((fields D.m fun u _ => D.mid p u) &&&
            (fields D.m fun _ v => D.mid q v)).testBit _ at hb
        simp only [Nat.testBit_and] at hb
        rw [testBit_fields hu hv hh,
          testBit_fields hu hv hh, testBit_fields hu hv hh, hM.1 _ _ _ hp hh hu,
          hM.1 _ _ _ hq hh hv, h₃, h₄, uses_iff.mpr hc'] at hb
        change (force (T.row i u v) fun r' => D.mid (T.row i p q) r').testBit h = true at hb
        rw [force_eq] at hb
        rwa [hM.1 _ _ _ hr hh hr'] at hb
      row_supply := fun hi hp hq ha hb hc hh =>
        hasSide_of_sideWit hM hp hq ((h₂ _ hi _ hp _ hq (uses_iff.mpr hc)).1.2 _ ha _ hb hh) }
  have := (h₁ _ hi _ hj).2 _ ha _ hb hh
  simp only [pairWit, Bool.or_eq_true, Bool.and_eq_true, anyRange_iff, Nat.beq_eq] at this
  rcases this with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end Tile

/-! ### Plans -/

/-- The pairs that the patch skips are allowed at an operation on the pair `(x, y)` of a frame:
only at the first operation, on the pair `(0, 1)` or `(1, 0)`, and only pairs at which an old
point would be a witness of `(a, b)` on `(0, 1)`, which the plan is used only without. -/
noncomputable def skipOK (D : Spec) (T : Tile) (first : Bool) (a b x y : ℕ) : Bool :=
  allRange D.m fun p => allRange D.m fun q =>
    imp (D.ok T.chord q p && Nat.beq (T.row 0 p q) 0) <| first &&
      ((Nat.beq x 0 && Nat.beq y 1 && Nat.beq (D.proj p) a && Nat.beq (D.proj (D.conv q)) b) ||
        (Nat.beq x 1 && Nat.beq y 0 && Nat.beq (D.proj q) a && Nat.beq (D.proj (D.conv p)) b))

/-- Whether a plan works: the operations `[k, x, y]` attach the patch `tiles k` to the pair
`(x, y)` of the frame `F`, whose label must be its chord, one after the other, and then a point
of the frame witnesses `(a, b)` on the pair `(0, 1)`. `first` says that no operation has been
done yet. -/
noncomputable def testPlan (D : Spec) (tiles : ℕ → Tile) (ops : List (List ℕ)) (F : Table)
    (a b : ℕ) (first : Bool) : Bool :=
  List.rec (motive := fun _ => Table → Bool → Bool)
    (fun F _ => anyRange F.size fun z =>
      Nat.beq (D.proj (F.lab 0 z)) a && Nat.beq (D.proj (F.lab z 1)) b)
    (fun op _ ih F first =>
      Nat.blt (nth 0 op 1) F.size && Nat.blt (nth 0 op 2) F.size &&
        Nat.beq (F.lab (nth 0 op 1) (nth 0 op 2)) (tiles (nth 0 op 0)).chord &&
        skipOK D (tiles (nth 0 op 0)) first a b (nth 0 op 1) (nth 0 op 2) &&
        ih (F.insert D (tiles (nth 0 op 0)) (nth 0 op 1) (nth 0 op 2)) false)
    ops F first

/-- A plan that works on a frame embedded in a network gives a larger network with a witness; at
the first operation, the network must have no witness yet. -/
theorem testPlan_sound {D : Spec} (hD : D.Lawful) {tiles : ℕ → Tile}
    (hT : ∀ k, (tiles k).IsOK D) {a b : ℕ} (ops : List (List ℕ)) :
    ∀ (F H : Table) (f : ℕ → ℕ) (first : Bool), H.IsNet D → F.Emb H f → 1 < F.size →
      (first = true → ∀ t < H.size, ¬(D.proj (H.lab (f 0) t) = a ∧ D.proj (H.lab t (f 1)) = b)) →
      testPlan D tiles ops F a b first = true →
      ∃ H' : Table, H'.IsNet D ∧ H.Extends H' ∧
        ∃ t < H'.size, D.proj (H'.lab (f 0) t) = a ∧ D.proj (H'.lab t (f 1)) = b := by
  induction ops with
  | nil =>
    intro F H f _ _ he h1 _ h
    simp only [testPlan, anyRange_iff, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨z, hz, h₁, h₂⟩ := h
    refine ⟨H, by assumption, Table.Extends.refl H, f z, (he z hz).1, ?_, ?_⟩
    · rw [(he 0 (by omega)).2 z hz]; exact h₁
    · rw [(he z hz).2 1 h1]; exact h₂
  | cons op ops ih =>
    intro F H f first hH he h1 hfresh h
    simp only [testPlan, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨hx, hy⟩, hc⟩, hskip⟩, h⟩ := h
    have hc' : H.lab (f (nth 0 op 1)) (f (nth 0 op 2)) = (tiles (nth 0 op 0)).chord :=
      ((he _ hx).2 _ hy).trans hc
    -- no point of the network has a pair that the patch skips
    have hu : ∀ v < H.size, (tiles (nth 0 op 0)).row 0 (H.lab (f (nth 0 op 1)) v)
        (H.lab (f (nth 0 op 2)) v) ≠ 0 := by
      intro v hv h0
      have hxv := hH.lt (he _ hx).1 hv
      have hyv := hH.lt (he _ hy).1 hv
      have hok := hc' ▸ hH.ok (he _ hx).1 (he _ hy).1 hv
      simp only [skipOK, allRange_iff, imp_eq_true, Bool.and_eq_true, Bool.or_eq_true,
        Nat.beq_eq] at hskip
      obtain ⟨hf, (⟨⟨⟨e0, e1⟩, ha⟩, hb⟩ | ⟨⟨⟨e1, e0⟩, ha⟩, hb⟩)⟩ :=
        hskip _ hxv _ hyv ⟨hok, h0⟩
      · rw [e0] at ha
        rw [e1, ← hH.conv (he 1 h1).1 hv] at hb
        exact hfresh hf v hv ⟨ha, hb⟩
      · rw [e0] at ha
        rw [e1, ← hH.conv (he 1 h1).1 hv] at hb
        exact hfresh hf v hv ⟨ha, hb⟩
    have hH' := hH.insert hD (hT _) (he _ hx).1 (he _ hy).1 hc' hu
    obtain ⟨H', hH'', hext, t, ht, h₁, h₂⟩ :=
      ih _ _ _ false hH' (he.insert hx hy) (by change 1 < F.size + _; omega) (by simp) h
    have e0 : Table.Emb.lift F H f 0 = f 0 := by simp [Table.Emb.lift, show 0 < F.size by omega]
    have e1 : Table.Emb.lift F H f 1 = f 1 := by simp [Table.Emb.lift, h1]
    rw [e0] at h₁
    rw [e1] at h₂
    exact ⟨H', hH'', Table.extends_insert.trans hext, t, ht, h₁, h₂⟩

/-- The frame of a pair `(x, y)` labelled `c` and a third point with the labels `p` from `x`
and `q` to `y`. -/
noncomputable def seedFrame (D : Spec) (c p q : ℕ) : Table :=
  ⟨3, fun i j => nth 0 (nth [] [[0, c, p], [D.conv c, 0, D.conv q], [D.conv p, q, 0]] i) j⟩

/-- The seeds are complete: on a pair labelled `c`, either `(c, 0, c)` is admitted, with the
third point `x` itself, or there is a demand `(a, b)` kept witnessed on `c` for which every
possible witness is admitted. -/
def SeedsOK (D : Spec) (allow : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ c < D.m, allow c 0 c = true ∨ ∃ a < D.base.k, ∃ b < D.base.k, D.hard c a b = true ∧
    ∀ p < D.m, ∀ q < D.m, D.ok p q c = true → D.proj p = a → D.proj q = b → allow c p q = true

theorem exists_seed {D : Spec} {allow : ℕ → ℕ → ℕ → Bool}
    (hs : SeedsOK D allow) {H : Table} (hH : H.IsNet D) {x y : ℕ} (hx : x < H.size)
    (hy : y < H.size) : ∃ p < D.m, ∃ q < D.m, allow (H.lab x y) p q = true ∧ ∃ t < H.size,
      (seedFrame D (H.lab x y) p q).Emb H (fun i => if i = 0 then x else if i = 1 then y else t)
    := by
  have self {v : ℕ} (hv : v < H.size) : H.lab v v = 0 := (hH.eq_zero_iff hv hv).mpr rfl
  have key : ∃ t < H.size, allow (H.lab x y) (H.lab x t) (H.lab t y) = true := by
    rcases hs _ (hH.lt hx hy) with h | ⟨a, ha, b, hb, h, force⟩
    · exact ⟨x, hx, by rw [self hx]; exact h⟩
    · obtain ⟨t, ht, h₁, h₂⟩ := hH.supply hx hy ha hb h
      exact ⟨t, ht, force _ (hH.lt hx ht) _ (hH.lt ht hy) (hH.ok hx ht hy) h₁ h₂⟩
  obtain ⟨t, ht, h⟩ := key
  refine ⟨_, hH.lt hx ht, _, hH.lt ht hy, h, t, ht, fun i hi => ?_⟩
  change i < 3 at hi
  have hc := hH.conv hx hy
  have hp := hH.conv hx ht
  have hq := hH.conv ht hy
  interval_cases i <;>
  refine ⟨by simp [hx, hy, ht], fun j hj => ?_⟩ <;> change j < 3 at hj <;> interval_cases j <;>
  simp [seedFrame, self hx, self hy, self ht, hc, hp, hq]

/-- The plans cover all cycles: for every admitted seed `(c, p, q)` and every cycle `(a, b, c')`
of the algebra on the atom `c'` of `c`, the demand is kept witnessed or some plan works on the
seed frame. -/
def PlansOK (D : Spec) (tiles : ℕ → Tile) (allow : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ c < D.m, ∀ p < D.m, ∀ q < D.m, allow c p q = true → ∀ a < D.base.k, ∀ b < D.base.k,
    D.base.cyc a b (D.proj c) = true →
      D.hard c a b = true ∨ ∃ ops, testPlan D tiles ops (seedFrame D c p q) a b true = true

/-- Patches that satisfy `Tile.IsOK`, the first of which has a point, the chord `0` and skips no
pair, together
with complete seeds and plans that cover all cycles, give a representation of `D.base` on the
natural numbers. -/
theorem exists_rep {D : Spec} (hD : D.Lawful) {tiles : ℕ → Tile} (hT : ∀ k, (tiles k).IsOK D)
    (grow : (tiles 0).chord = 0 ∧ 0 < (tiles 0).n ∧
      ∀ p < D.m, ∀ q < D.m, D.ok 0 q p = true → (tiles 0).row 0 p q ≠ 0) {allow : ℕ → ℕ → ℕ → Bool}
    (hs : SeedsOK D allow) (hp : PlansOK D tiles allow) : Nonempty (D.base.Rep ℕ) := by
  let G (S : Table) := ∃ H : Table, H.IsNet D ∧ 0 < H.size ∧ S = H.stage D
  refine exists_rep_of_extensions D.base G ⟨_, ⟨Table.one, Table.isNet_one hD, Nat.one_pos, rfl⟩,
    Nat.one_pos⟩ ?_ ?_
  · rintro S ⟨H, hH, -, rfl⟩
    exact hH.stage hD
  rintro S ⟨H, hH, hpos, rfl⟩ i j a b
  -- first witness the cycle, if it is one
  have fill : ∃ H' : Table, H'.IsNet D ∧ H.Extends H' ∧ (i < H.size → j < H.size →
      a < D.base.k → b < D.base.k → D.base.cyc a b (D.proj (H.lab i j)) = true →
      ∃ z < H'.size, D.proj (H'.lab i z) = a ∧ D.proj (H'.lab z j) = b) := by
    by_cases hact : i < H.size ∧ j < H.size ∧ a < D.base.k ∧ b < D.base.k ∧
        D.base.cyc a b (D.proj (H.lab i j)) = true
    · obtain ⟨hi, hj, ha, hb, hcyc⟩ := hact
      by_cases hold : ∃ t < H.size, D.proj (H.lab i t) = a ∧ D.proj (H.lab t j) = b
      · exact ⟨H, hH, Table.Extends.refl H, fun _ _ _ _ _ => hold⟩
      obtain ⟨p, hp', q, hq', hallow, t, ht, he⟩ := exists_seed hs hH hi hj
      rcases hp _ (hH.lt hi hj) p hp' q hq' hallow a ha b hb hcyc with hh | ⟨ops, hw⟩
      · exact ⟨H, hH, Table.Extends.refl H, fun _ _ _ _ _ => hH.supply hi hj ha hb hh⟩
      · obtain ⟨H', hH', hext, z, hz, h₁, h₂⟩ :=
          testPlan_sound hD hT _ _ H _ true hH he (show 1 < 3 by decide)
            (fun _ t ht h => hold ⟨t, ht, h⟩) hw
        exact ⟨H', hH', hext, fun _ _ _ _ _ => ⟨z, hz, h₁, h₂⟩⟩
    · exact ⟨H, hH, Table.Extends.refl H, fun hi hj ha hb hc => (hact ⟨hi, hj, ha, hb, hc⟩).elim⟩
  obtain ⟨H', hH', hext, hw⟩ := fill
  -- then make the network larger
  have h0 : 0 < H'.size := hpos.trans_le hext.1
  have hc : H'.lab 0 0 = (tiles 0).chord := by rw [grow.1]; exact (hH'.eq_zero_iff h0 h0).mpr rfl
  let M := H'.insert D (tiles 0) 0 0
  have hM : M.IsNet D := hH'.insert hD (hT 0) h0 h0 hc fun v hv =>
    grow.2.2 _ (hH'.lt h0 hv) _ (hH'.lt h0 hv)
      (by have := hH'.ok h0 h0 hv; rwa [hc, grow.1] at this)
  have hext' : H.Extends M := hext.trans Table.extends_insert
  refine ⟨M.stage D, ⟨M, hM, h0.trans_le Table.extends_insert.1, rfl⟩,
    by change H.size < H'.size + _; have := grow.2.1; have := hext.1; omega,
    ⟨hext'.1, fun i hi j hj => by simp [Table.stage, hext'.2 i hi j hj]⟩, ?_⟩
  intro hi hj ha hb hcyc
  obtain ⟨z, hz, h₁, h₂⟩ := hw hi hj ha hb hcyc
  have hz' : z < M.size := hz.trans_le Table.extends_insert.1
  refine ⟨z, hz', ?_, ?_⟩
  · change D.proj (M.lab i z) = a
    rw [Table.extends_insert.2 i (hi.trans_le hext.1) z hz]; exact h₁
  · change D.proj (M.lab z j) = b
    rw [Table.extends_insert.2 z hz j (hj.trans_le hext.1)]; exact h₂

/-! ### Masks -/

/-- The number whose bit `b` is `f b`, for `b < n`. -/
noncomputable def maskOf (n : ℕ) (f : ℕ → Bool) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun b acc => Nat.lor acc (Bool.rec (motive := fun _ => ℕ) 0 (Nat.shiftLeft 1 b) (f b))) n

theorem testBit_maskOf {n : ℕ} {f : ℕ → Bool} {b : ℕ} (hb : b < n) :
    (maskOf n f).testBit b = f b := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (maskOf n f ||| Bool.rec (motive := fun _ => ℕ) 0 (1 <<< n) (f n)).testBit b = _
    rw [Nat.testBit_or]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · rw [ih hb]
      cases f n
      · simp
      · simp [Nat.testBit_shiftLeft, Nat.testBit_one_eq_true_iff_self_eq_zero]; omega
    · have h0 : (maskOf b f).testBit b = false := by
        clear ih hb
        induction b using Nat.strong_induction_on with
        | _ b _ =>
          have : maskOf b f < 2 ^ b := by
            clear * -
            induction b with
            | zero => simp [maskOf]
            | succ b ih =>
              change (maskOf b f ||| Bool.rec (motive := fun _ => ℕ) 0 (1 <<< b) (f b)) < _
              have h2 : Bool.rec (motive := fun _ => ℕ) 0 (1 <<< b) (f b) < 2 ^ (b + 1) := by
                cases f b <;> simp [Nat.shiftLeft_eq, Nat.pow_succ]
              exact Nat.or_lt_two_pow (lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega)
                (by omega))) h2
          exact Nat.testBit_lt_two_pow this
      rw [h0]
      cases f b <;> simp [Nat.testBit_shiftLeft]

theorem testBit_lorL_iff {α : Type} {l : List α} {f : α → ℕ} {i : ℕ}
    (h : (lorL l f).testBit i = true) : ∃ x ∈ l, (f x).testBit i = true := by
  induction l with
  | nil => simp [lorL] at h
  | cons y l ih =>
    change (f y ||| lorL l f).testBit i = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨y, List.mem_cons_self .., h⟩
    · obtain ⟨x, hx, h⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-! ### Certificates -/

/-- A patch as data: its chord, the rows of the labels among its new points, and for each new
point the list of its labels to the old points, at the position `p * m + q` for the labels `p`
and `q` from the two ends of the chord, where `m` is the number of fine atoms. -/
structure TileData where
  /-- The label of the pair to which the patch is attached. -/
  chord : ℕ
  /-- The rows of the labels among the new points. -/
  inside : List (List ℕ)
  /-- The labels from each new point to the old points. -/
  rows : List (List ℕ)

/-- A certificate: the fine atoms, given as a code (`FastRef.code m conv cycles`) with the list
`proj` of their atoms in the algebra; the demands kept witnessed, bit `(c * k + a) * k + b` of
`witnessed` for the demand `(a, b)` on `c`, where `k` is the number of atoms of the algebra; the
patches; the admitted seeds, bit `(c * m + p) * m + q` of `seeds`; and the plans, each a list whose
first entry is `[c, p, q, a, b]` and whose other entries are the operations `[k, x, y]` of the
plan for the cycle `(a, b)` on a pair labelled `c` with the seed `(c, p, q)`. -/
structure Data where
  /-- The number of fine atoms. -/
  m : ℕ
  /-- The converses of the fine atoms. -/
  conv : List ℕ
  /-- The triangles of fine atoms that may occur, as a mask. -/
  cycles : ℕ
  /-- The atom of the algebra of each fine atom. -/
  proj : List ℕ
  /-- The demands kept witnessed, as a mask. -/
  witnessed : ℕ
  /-- The patches. -/
  tiles : List TileData
  /-- The admitted seeds, as a mask. -/
  seeds : ℕ
  /-- The plans. -/
  plans : List (List (List ℕ))

namespace Data

variable (C : CycleCode) (d : Data)

/-- The fine atoms of a certificate for the coded atom structure `C`. -/
noncomputable def spec : Spec where
  base := C
  m := d.m
  conv := nth 0 d.conv
  ok a b c := bit d.cycles (Nat.add (Nat.mul (Nat.add (Nat.mul a d.m) b) d.m) c)
  proj := nth 0 d.proj
  hard c a b := bit d.witnessed (Nat.add (Nat.mul (Nat.add (Nat.mul c C.k) a) C.k) b)
  mid a c := maskOf d.m fun b => bit d.cycles (Nat.add (Nat.mul (Nat.add (Nat.mul a d.m) b) d.m) c)
  pmask b := maskOf d.m fun h => Nat.beq (nth 0 d.proj h) b

theorem masks : (d.spec C).Masks := by
  refine ⟨fun a b c _ hb _ => testBit_maskOf hb, fun h b hh => ?_⟩
  change (maskOf d.m fun h => Nat.beq (nth 0 d.proj h) b).testBit h = _
  rw [testBit_maskOf (n := d.m) hh]
  cases e : Nat.beq (nth 0 d.proj h) b
  · exact (decide_eq_false fun h' => by
      change nth 0 d.proj h = b at h'
      rw [h', Nat.beq_refl] at e; contradiction).symm
  · exact (decide_eq_true (Nat.eq_of_beq_eq_true e)).symm

/-- The entries of a list (below `256`) as the bytes of a number, the first one lowest. -/
noncomputable def pack (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ acc => Nat.lor x (Nat.shiftLeft acc 8)) l

/-- The patch number `k`; past the end of the list, a patch without points. The rows are read
from numbers (`pack`), which the kernel builds once for each row: an entry is then one shift
instead of a walk along the list. -/
noncomputable def tile (k : ℕ) : Tile :=
  let t := nth ⟨0, [], []⟩ d.tiles k
  ⟨t.inside.length, t.chord, fun i j => nth 0 (nth [] t.inside i) j,
    fun i p q =>
      Nat.land (Nat.shiftRight (pack (nth [] t.rows i)) (Nat.mul 8 (Nat.add (Nat.mul p d.m) q)))
        255⟩

/-- Whether the seed `(c, p, q)` is admitted. -/
noncomputable def allow (c p q : ℕ) : Bool :=
  bit d.seeds (Nat.add (Nat.mul (Nat.add (Nat.mul c d.m) p) d.m) q)

/-- The number of the key `[c, p, q, a, b]` of a plan, for an algebra with `k` atoms. -/
noncomputable def key (k c p q a b : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul c d.m) p) d.m) q) k) a)
    k) b

/-- The number of the first entry of a list, as a key. -/
noncomputable def keyOf (k : ℕ) (l : List ℕ) : ℕ :=
  d.key k (nth 0 l 0) (nth 0 l 1) (nth 0 l 2) (nth 0 l 3) (nth 0 l 4)

/-- The keys of all plans, as the bits of a number. -/
noncomputable def keys (k : ℕ) : ℕ :=
  lorL d.plans fun e => Nat.shiftLeft 1 (d.keyOf k (nth [] e 0))

/-- The check of the fine atoms: they are lawful (`FastRef.checkLawful`), and `Spec.Lawful`. -/
noncomputable def checkSpec : Bool :=
  checkLawful d.m d.conv d.cycles &&
  (allRange d.m fun a =>
    Nat.blt (nth 0 d.proj a) C.k && (Nat.beq (nth 0 d.proj a) 0 == Nat.beq a 0) &&
      Nat.beq (nth 0 d.proj (nth 0 d.conv a)) (C.conv (nth 0 d.proj a)) &&
      (allRange C.k fun x => allRange C.k fun y =>
        imp ((d.spec C).hard a x y) ((d.spec C).hard (nth 0 d.conv a) (C.conv y) (C.conv x))) &&
      allRange d.m fun b => allRange d.m fun c =>
        imp ((d.spec C).ok a b c) (C.cyc (nth 0 d.proj a) (nth 0 d.proj b) (nth 0 d.proj c))) &&
  allRange C.k fun x => allRange C.k fun y => !(d.spec C).hard 0 x y

/-- The check of the patch number `i`, for an algebra with `k` atoms. It depends on the algebra
only through `k`, so that it can be stated by itself. -/
noncomputable def checkTile (k : ℕ) (i : ℕ) : Bool :=
  (d.tile i).check (d.spec ⟨k, id, 0⟩)

/-- The check of the plan number `i`, for an algebra with `k` atoms: its key `[c, p, q, a, b]`
is in range, and it works on the seed frame of `(c, p, q)` for the cycle `(a, b)`. -/
noncomputable def checkPlan (k : ℕ) (i : ℕ) : Bool :=
  let e := nth [] d.plans i
  let l := nth [] e 0
  Nat.blt (nth 0 l 0) d.m && Nat.blt (nth 0 l 1) d.m && Nat.blt (nth 0 l 2) d.m &&
    Nat.blt (nth 0 l 3) k && Nat.blt (nth 0 l 4) k &&
    testPlan (d.spec ⟨k, id, 0⟩) d.tile e.tail
      (seedFrame (d.spec ⟨k, id, 0⟩) (nth 0 l 0) (nth 0 l 1) (nth 0 l 2)) (nth 0 l 3) (nth 0 l 4)
      true

/-- The check of the `n` plans from the number `lo` on, which is meant to be a theorem of its
own. -/
noncomputable def checkPlans (k lo n : ℕ) : Bool :=
  allRange n fun j => d.checkPlan k (Nat.add lo j)

/-- The check of the seeds, that every cycle is kept witnessed, witnessed in the seed frame, or
has a plan (by its key), and that the first patch has a point and the chord `0` and skips no
pair. -/
noncomputable def checkCover : Bool :=
  Nat.beq (d.tile 0).chord 0 && Nat.blt 0 (d.tile 0).n &&
  (allRange d.m fun p => allRange d.m fun q =>
    imp ((d.spec C).ok 0 q p) (!Nat.beq ((d.tile 0).row 0 p q) 0)) &&
  (allRange d.m fun c => d.allow c 0 c || anyRange C.k fun a => anyRange C.k fun b =>
    (d.spec C).hard c a b && allRange d.m fun p => allRange d.m fun q =>
      imp ((d.spec C).ok p q c && Nat.beq (nth 0 d.proj p) a && Nat.beq (nth 0 d.proj q) b)
        (d.allow c p q)) &&
  allRange d.m fun c => allRange d.m fun p => allRange d.m fun q => imp (d.allow c p q) <|
    allRange C.k fun a => allRange C.k fun b => imp (C.cyc a b (nth 0 d.proj c)) <|
      (d.spec C).hard c a b ||
        testPlan (d.spec C) d.tile [] (seedFrame (d.spec C) c p q) a b true ||
        bit (d.keys C.k) (d.key C.k c p q a b)

variable {C d}

theorem lawful_of_checkSpec (hC : C.Lawful) (h : d.checkSpec C = true) : (d.spec C).Lawful := by
  simp only [checkSpec, Bool.and_eq_true, allRange_iff, imp_eq_true, Nat.blt_eq, Nat.beq_eq,
    beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hl, h₁⟩, h₂⟩ := h
  have hF := lawful_of_checkLawful hl
  have hok (a b c : ℕ) : (d.spec C).ok a b c = (code d.m d.conv d.cycles).cyc a b c :=
    code_cyc.symm
  refine
    { base := hC
      pos := hF.pos
      conv_lt := hF.conv_lt
      conv_conv := hF.conv_conv
      conv_eq_zero := hF.conv_eq_zero_iff
      ok_zero := by rw [hok]; exact (hF.cyc_zero_left hF.pos hF.pos).mpr rfl
      ok_rotate := fun {a b c} ha hb hc h => ?_
      ok_reverse := fun ha hb hc h => by rw [hok] at h ⊢; exact hF.cyc_conv ha hb hc h
      proj_lt := fun ha => (h₁ _ ha).1.1.1.1
      proj_eq_zero := fun {a} ha => by
        change nth 0 d.proj a = 0 ↔ a = 0
        rw [← Nat.beq_eq, (h₁ _ ha).1.1.1.2, Nat.beq_eq]
      proj_conv := fun ha => (h₁ _ ha).1.1.2
      proj_cyc := fun ha hb hc h => (h₁ _ ha).2 _ hb _ hc h
      hard_conv := fun hc ha hb h => (h₁ _ hc).1.2 _ ha _ hb h
      hard_zero := fun ha hb => h₂ _ ha _ hb }
  rw [hok] at h ⊢
  have h' := hF.cyc_left (hF.conv_lt hb) (hF.conv_lt ha) (hF.conv_lt hc) (hF.cyc_conv ha hb hc h)
  rwa [hF.conv_conv hb] at h'

theorem isOK_tile (h : ∀ i < d.tiles.length, d.checkTile C.k i = true) (i : ℕ) :
    (d.tile i).IsOK (d.spec C) := by
  by_cases hi : i < d.tiles.length
  · exact Tile.isOK_of_check (masks ⟨C.k, id, 0⟩ d) (h i hi)
  · have e : nth ⟨0, [], []⟩ d.tiles i = ⟨0, [], []⟩ := by
      rw [nth_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
        Option.getD_none]
    have hn : (d.tile i).n = 0 := by simp only [tile, e, List.length_nil]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega

theorem key_inj {k c p q a b c' p' q' a' b' : ℕ} (hp : p < d.m) (hq : q < d.m) (ha : a < k)
    (hb : b < k) (hp' : p' < d.m) (hq' : q' < d.m) (ha' : a' < k) (hb' : b' < k)
    (h : d.key k c p q a b = d.key k c' p' q' a' b') :
    c = c' ∧ p = p' ∧ q = q' ∧ a = a' ∧ b = b' := by
  have split {x y u v n : ℕ} (hu : u < n) (hv : v < n) (h : x * n + u = y * n + v) :
      x = y ∧ u = v := by
    have e1 : (x * n + u) / n = x := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu, Nat.zero_add]
    have e2 : (y * n + v) / n = y := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hv, Nat.zero_add]
    have hx : x = y := by rw [← e1, ← e2, h]
    subst hx
    exact ⟨rfl, by omega⟩
  simp only [key, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨h₁, rfl⟩ := split hb hb' h
  obtain ⟨h₂, rfl⟩ := split ha ha' h₁
  obtain ⟨h₃, rfl⟩ := split hq hq' h₂
  obtain ⟨rfl, rfl⟩ := split hp hp' h₃
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The checks of the plans in batches: those from `lo` to `lo + n` and those below `lo`. -/
theorem checkPlan_batch {k lo n : ℕ} (h : d.checkPlans k lo n = true)
    (h' : ∀ i < lo, d.checkPlan k i = true) : ∀ i < lo + n, d.checkPlan k i = true := by
  intro i hi
  by_cases hl : i < lo
  · exact h' i hl
  · have := (allRange_iff.mp h) (i - lo) (by omega)
    rwa [show Nat.add lo (i - lo) = i by change lo + (i - lo) = i; omega] at this

theorem checkPlan_zero {k : ℕ} : ∀ i < 0, d.checkPlan k i = true :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-- A certificate that passes the checks gives a representation of the coded atom structure. -/
theorem exists_rep (hC : C.Lawful) (hs : d.checkSpec C = true)
    (ht : ∀ i < d.tiles.length, d.checkTile C.k i = true)
    (hp : ∀ i < d.plans.length, d.checkPlan C.k i = true) (hc : d.checkCover C = true) :
    Nonempty (C.Rep ℕ) := by
  simp only [checkCover, Bool.and_eq_true, allRange_iff, anyRange_iff, imp_eq_true, Nat.blt_eq,
    Nat.beq_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨h0, h0'⟩, hfull⟩, hseed⟩, hcover⟩ := hc
  refine Patches.exists_rep (lawful_of_checkSpec hC hs) (isOK_tile ht)
    ⟨h0, h0', fun p hp q hq h => Nat.ne_of_beq_eq_false (by
      have := hfull p hp q hq h; simpa using this)⟩
    (fun c hc => (hseed c hc).imp id fun ⟨a, ha, b, hb, hh, hw⟩ =>
      ⟨a, ha, b, hb, hh, fun p hp q hq h₁ h₂ h₃ => hw p hp q hq ⟨⟨h₁, h₂⟩, h₃⟩⟩)
    (fun c hc p hq' q hq ha a ha' b hb hcyc => ?_)
  rcases hcover c hc p hq' q hq ha a ha' b hb hcyc with (hh | hw) | hk
  · exact Or.inl hh
  · exact Or.inr ⟨[], hw⟩
  right
  rw [bit_eq] at hk
  obtain ⟨e, he, hbit⟩ := testBit_lorL_iff hk
  obtain ⟨i, hi, rfl⟩ : ∃ i < d.plans.length, nth [] d.plans i = e := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact ⟨i, hi, by rw [nth_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some]⟩
  have hpl := hp i hi
  simp only [checkPlan, Bool.and_eq_true, Nat.blt_eq] at hpl
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hw⟩ := hpl
  change (1 <<< _).testBit _ = true at hbit
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at hbit
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
    key_inj h2 h3 h4 h5 hq' hq ha' hb (of_decide_eq_true hbit)
  exact ⟨_, hw⟩

end Data

end Patches

namespace IntegralAtom

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is representable when a certificate of patches
(`Patches.Data`) passes `Patches.Data.checkSpec`, `Patches.Data.checkTile` for each of its
patches, `Patches.Data.checkPlan` for each of its `np` plans, and `Patches.Data.checkCover`. -/
theorem representable_of_patches {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))] (d : Patches.Data)
    (hs : d.checkSpec (cycleCode g) = true)
    (ht : ∀ i < d.tiles.length, d.checkTile (1 + s + 2 * n) i = true) (np : ℕ)
    (hn : Nat.beq d.plans.length np = true)
    (hp : ∀ i < np, d.checkPlan (1 + s + 2 * n) i = true)
    (hc : d.checkCover (cycleCode g) = true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) :=
  (cycleCodeSound g).representable_iff.mpr
    ⟨ℕ, inferInstance, Patches.Data.exists_rep (cycleCodeSound g).lawful hs ht
      (Nat.eq_of_beq_eq_true hn ▸ hp) hc⟩

end IntegralAtom

end Cslib.RelationAlgebra
