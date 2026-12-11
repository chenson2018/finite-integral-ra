/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.BoundedStars
public import Solution.Theory.TraceTables
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Shells and flows of a star atom

For a representation `R` of a code with five symmetric atoms (coded `0` to `4`, as a `Color`),
the *shell* `ball R x c` is the set of points at the atom `c` from `x`, and `cnt R s x y c`
counts the `s`-neighbours of `y` in the shell `c` of `x`. With the star atom `s` of
`Solution.Theory.BoundedStars`:

* the counts of a pair add up to the degree of `s` at `y` (`total`), are positive exactly on
  the cycles of the code (`positive`), and are at most two on the two middle atoms
  (`cap_middle`), which gives the `Signature` of a pair;
* a *flow*: for weights `w` with `w i j = -w j i`, the weighted counts over all points `y` add up
  to a fixed amount, because the `s`-edges between two shells are counted from both sides
  (`conservation`); if every point other than `x` has a nonpositive price, this bounds the
  number of points (`outcome`);
* the *mass* `mass R s x k j` of the `s`-edges between the shells `k` and `j` of `x` is symmetric
  in `k` and `j` (`mass_symmetric`), adds up to five times the shell when `s` has five
  neighbours everywhere (`mass_sum`), and is even on the diagonal (`mass_even`);
* two parity and covering arguments on a regular graph of degree five (`six`, `cover`).

The arguments are due to another agent of this project.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace StarFlow

open Finset Bounded

/-- The five atoms. -/
abbrev Color := Fin 5

variable {X : Type*} [Fintype X] {C : CycleCode} (R : C.Rep X)

/-- The points at the atom `c` from `x`. -/
def ball (x : X) (c : ℕ) : Finset X := univ.filter fun y => R.L x y = c

theorem mem_ball (x y : X) (c : ℕ) : y ∈ ball R x c ↔ R.L x y = c := by simp [ball]

/-- The atom of a pair, as a `Color`. -/
def color (rank : C.k = 5) (x y : X) : Color := ⟨R.L x y, rank ▸ R.lt x y⟩

variable [DecidableEq X]

/-- The `s`-neighbours of `y` at the atom `c` from `x`. -/
def cnt (s : ℕ) (x y : X) (c : Color) : ℕ := (ball R y s ∩ ball R x c).card

theorem positive (sym : ∀ u v, R.L u v = R.L v u) (rank : C.k = 5) (s : Color) (x y : X)
    (c : Color) : 0 < cnt R s x y c ↔ C.cyc c s (R.L x y) = true := by
  rw [cnt, card_pos]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨a, b⟩ := mem_inter.mp hw
    have h := R.cyc x y w
    rwa [(mem_ball _ _ _ _).1 b, sym w y, (mem_ball _ _ _ _).1 a] at h
  · intro h
    obtain ⟨w, a, b⟩ := R.wit x y c s (by rw [rank]; exact c.isLt) (by rw [rank]; exact s.isLt) h
    exact ⟨w, mem_inter.mpr ⟨(mem_ball _ _ _ _).2 ((sym _ _).trans b), (mem_ball _ _ _ _).2 a⟩⟩

theorem total (rank : C.k = 5) (s : Color) (x y : X) :
    ∑ c : Color, cnt R s x y c = (ball R y s).card := by
  have dis : (↑(univ : Finset Color) : Set Color).PairwiseDisjoint
      (fun c : Color => ball R y s ∩ ball R x c) := by
    intro i _ j _ ne
    change Disjoint _ _
    rw [disjoint_left]
    intro w hw gw
    apply ne
    apply Fin.ext
    exact ((mem_ball _ _ _ _).1 (mem_inter.mp hw).2).symm.trans
      ((mem_ball _ _ _ _).1 (mem_inter.mp gw).2)
  have eq : univ.biUnion (fun c : Color => ball R y s ∩ ball R x c) = ball R y s := by
    ext w
    constructor
    · intro h
      obtain ⟨_, _, z⟩ := mem_biUnion.mp h
      exact (mem_inter.mp z).1
    · intro h
      let c : Color := ⟨_, rank ▸ R.lt x w⟩
      exact mem_biUnion.mpr ⟨c, mem_univ _, mem_inter.mpr ⟨h, (mem_ball _ _ _ _).2 rfl⟩⟩
  rw [← eq, card_biUnion dis]
  rfl

/-- A point has at most two `s`-neighbours at one of the middle atoms `a` and `b` from `x`. -/
theorem cap_middle {P : Colors} (G : StarGraph R.L P) (x y : X) (c : Color)
    (mid : c.val = P.a ∨ c.val = P.b) : cnt R P.s x y c ≤ 2 := by
  by_contra! hi
  obtain ⟨a, b, d, ha, hb, hd, ab, ad, bd⟩ := two_lt_card_iff.mp hi
  have pair (u v : X) (hu : u ∈ ball R y P.s ∩ ball R x c) (hv : v ∈ ball R y P.s ∩ ball R x c)
      (ne : u ≠ v) : R.L u v = (if c.val = P.a then P.b else P.a) := by
    have g := G.two y u v ne ((mem_ball _ _ _ _).1 (mem_inter.mp hu).1)
      ((mem_ball _ _ _ _).1 (mem_inter.mp hv).1)
    have a := (mem_ball _ _ _ _).1 (mem_inter.mp hu).2
    have b := (mem_ball _ _ _ _).1 (mem_inter.mp hv).2
    rcases mid with q | q
    · simp only [q, ↓reduceIte]
      exact g.resolve_left (fun h => (G.triangle x u v).1 ⟨a.trans q, h, b.trans q⟩)
    · have nq : ¬c.val = P.a := fun h => G.diff (h.symm.trans q)
      simp only [nq, ↓reduceIte]
      exact g.resolve_right (fun h => (G.triangle x u v).2 ⟨a.trans q, h, b.trans q⟩)
  have x₁ := pair a b ha hb ab
  have x₂ := pair b d hb hd bd
  have x₃ := pair a d ha hd ad
  split_ifs at x₁ x₂ x₃
  · exact (G.triangle a b d).2 ⟨x₁, x₂, x₃⟩
  · exact (G.triangle a b d).1 ⟨x₁, x₂, x₃⟩

/-- The price of a pair with the atom `k` and the counts `h`. -/
def price (scale : ℤ) (w : Color → Color → ℤ) (k : Color) (h : Color → ℕ) : ℤ :=
  scale + ∑ j, w k j * (h j : ℤ)

/-- Flow conservation: with antisymmetric weights, the prices of all pairs at `x` add up to
`scale` times the number of points. -/
theorem conservation (rank : C.k = 5) (sym : ∀ u v, R.L u v = R.L v u) (s : Color) (x : X)
    (scale : ℤ) (w : Color → Color → ℤ) (skew : ∀ i j, w i j = -w j i) :
    ∑ y, price scale w (color R rank x y) (cnt R s x y) = scale * Fintype.card X := by
  let K := color R rank x
  let mass (i j : Color) := ∑ y ∈ ball R x i, cnt R s x y j
  have ex (i j : Color) : mass i j = mass j i :=
    exchange (fun y => ball R y s) _ _ (fun u v => by simp [mem_ball, sym u v])
  have byColor (v : X → ℤ) : ∑ y, v y = ∑ i : Color, ∑ y ∈ ball R x i, v y := by
    simp only [ball, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    have obs (i : Color) : R.L x y = i.val ↔ i = K y := by
      change _ ↔ i = ⟨_, _⟩
      rw [Fin.ext_iff]
      exact eq_comm
    simp only [obs, Finset.sum_ite_eq', mem_univ, ite_true]
  have terms : (∑ y, ∑ j, w (K y) j * (cnt R s x y j : ℤ)) = ∑ i, ∑ j, w i j * (mass i j : ℤ) := by
    rw [byColor]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp only [mass, Nat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro y h
    have q : K y = i := Fin.ext ((mem_ball _ _ _ _).1 h)
    rw [q]
  have cancel : (∑ i, ∑ j, w i j * (mass i j : ℤ)) = 0 := by
    have eq : (∑ i, ∑ j, w i j * (mass i j : ℤ)) = -(∑ i, ∑ j, w i j * (mass i j : ℤ)) := by
      conv_lhs => rw [sum_comm]
      simp only [← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [skew j i, ex j i, neg_mul]
    omega
  simp only [price, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  change _ + (∑ y, ∑ j, w (K y) j * (cnt R s x y j : ℤ)) = _
  rw [terms, cancel, add_zero, mul_comm]

omit [DecidableEq X] in
theorem bound_and_saturation (q : X → ℤ) (x : X) (upper : ℤ)
    (row : ∀ y, y ≠ x → q y ≤ 0) (root : q x ≤ upper) :
    (∑ y, q y) ≤ upper ∧ ((∑ y, q y) = upper → ∀ y, y ≠ x → q y = 0) := by
  classical
  let target (y : X) : ℤ := if y = x then upper else 0
  have each (y : X) : q y ≤ target y := by
    by_cases e : y = x <;> simp [target, e, root, row]
  have sumt : (∑ y, target y) = upper := by simp [target]
  refine ⟨sumt ▸ sum_le_sum (fun y _ => each y), ?_⟩
  intro eq y ne
  by_contra bad
  have lt : q y < target y := by
    dsimp [target]
    simp only [ne, ↓reduceIte]
    have := row y ne
    omega
  have ss := sum_lt_sum (s := univ) (fun y _ => each y) ⟨y, mem_univ _, lt⟩
  rw [sumt, eq] at ss
  exact lt_irrefl _ ss

/-! ### Signatures -/

/-- The counts `h` of a pair with the atom `k`: at most five, at most two on the middle atoms,
and positive exactly on the cycles of the code. -/
structure Signature (C : CycleCode) (s a b k : Color) (h : Color → ℕ) : Prop where
  sum : h 0 + h 1 + h 2 + h 3 + h 4 ≤ 5
  middle : h a ≤ 2 ∧ h b ≤ 2
  seen : ∀ j, 0 < h j ↔ C.cyc j s k = true

theorem sum_five {A : Type*} [AddCommMonoid A] (v : Color → A) :
    ∑ j, v j = v 0 + v 1 + v 2 + v 3 + v 4 := by
  simp [Fin.sum_univ_succ, add_assoc]

variable {R} {P : Colors}

omit [DecidableEq X] in
theorem degree_le (G : StarGraph R.L P) (v : X) : (ball R v P.s).card ≤ 5 := by
  have h := (valency G v).2
  simpa [Nbr, ball, Fintype.card_subtype] using h

theorem signature (G : StarGraph R.L P) (rank : C.k = 5) (s a b : Color) (hs : s.val = P.s)
    (ha : a.val = P.a) (hb : b.val = P.b) (x y : X) :
    Signature C s a b (color R rank x y) (cnt R s x y) := by
  constructor
  · rw [← sum_five, total R rank, hs]
    exact degree_le G y
  · rw [hs]
    exact ⟨cap_middle R G _ _ a (.inl ha), cap_middle R G _ _ b (.inr hb)⟩
  · exact positive R G.sym rank s x y

/-- If the price of the pair `(x, x)` is `scale * (1 + gamma * |ball x s|)` and the price of
every other pair is nonpositive, then flow conservation bounds the number of points, and
equality forces every other price to vanish. -/
theorem outcome (G : StarGraph R.L P) (rank : C.k = 5) (s : Color)
    (w : Color → Color → ℤ) (skew : ∀ i j, w i j = -w j i) (scale gamma : ℤ)
    (x : X) (row : ∀ y, let k := color R rank x y; let h := cnt R s x y
      (k = 0 → price scale w k h = scale * (1 + gamma * h s)) ∧ (k ≠ 0 → price scale w k h ≤ 0)) :
    scale * Fintype.card X ≤ scale * (1 + gamma * (ball R x s).card) ∧
    (scale * Fintype.card X = scale * (1 + gamma * (ball R x s).card) →
      ∀ y, y ≠ x → price scale w (color R rank x y) (cnt R s x y) = 0) := by
  let q (y : X) := price scale w (color R rank x y) (cnt R s x y)
  have nr (y : X) (ne : y ≠ x) : q y ≤ 0 :=
    (row y).2 (fun h => ne (((R.eq_zero_iff _ _).1 (congrArg Fin.val h)).symm))
  have atx : color R rank x x = 0 := Fin.ext ((R.eq_zero_iff _ _).2 rfl)
  have base := (row x).1 atx
  change q x = scale * (1 + gamma * (cnt R s x x s : ℤ)) at base
  simp only [cnt, inter_self] at base
  have all := bound_and_saturation q x _ nr base.le
  have eq := conservation R rank G.sym s x scale w skew
  change (∑ y, q y) = _ at eq
  simpa only [eq] using all

theorem root_middle_zero (s c : Color) (ne : s ≠ c) (x : X) : cnt R s x x c = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y h
  obtain ⟨u, v⟩ := mem_inter.mp h
  exact ne (Fin.ext (((mem_ball _ _ _ _).1 u).symm.trans ((mem_ball _ _ _ _).1 v)))

/-! ### Shells -/

variable (R)

omit [DecidableEq X] in
theorem shell_partition (rank : C.k = 5) (x : X) :
    (ball R x 0).card + (ball R x 1).card + (ball R x 2).card + (ball R x 3).card +
      (ball R x 4).card = Fintype.card X := by
  have eq (c : Color) : univ.filter (fun y => color R rank x y = c) = ball R x c := by
    ext y
    simp [color, Fin.ext_iff, ball]
  have h := Finset.sum_fiberwise' univ (color R rank x) (fun _ : Color => (1 : ℕ))
  simp only [sum_const, Nat.nsmul_eq_mul, Nat.mul_one, card_univ, eq, sum_five] at h
  exact h

omit [DecidableEq X] in
theorem shell_zero (x : X) : (ball R x 0).card = 1 := by
  have h : ball R x 0 = {x} := by
    ext z
    simp [ball, R.eq_zero_iff, eq_comm]
  rw [h, card_singleton]

/-- The counts of a pair are entries of its intersection table (`Trace.entry`). -/
theorem sparse_entry (rank : C.k = 5) (x y : X) (s j : Color) :
    Trace.entry (color R rank) x y s j = cnt R s x y j := by
  unfold Trace.entry cnt
  congr 1
  ext z
  simp [ball, color, Fin.ext_iff]

omit [DecidableEq X] in
/-- The entries of the intersection tables are positive exactly on the cycles of the code. -/
theorem entry_pos (sym : ∀ x y, R.L x y = R.L y x) (rank : C.k = 5) (x y : X) (a b : Color) :
    0 < Trace.entry (color R rank) x y a b ↔ C.cyc b a (R.L x y) = true := by
  change 0 < (univ.filter _).card ↔ _
  rw [card_pos]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨e, f⟩ := (mem_filter.mp hw).2
    have cy := R.cyc x y w
    rw [sym w y, show R.L x w = b.val from congrArg Fin.val f,
      show R.L y w = a.val from congrArg Fin.val e] at cy
    exact cy
  · intro c
    obtain ⟨w, h, k⟩ := R.wit x y b a (by rw [rank]; exact b.isLt) (by rw [rank]; exact a.isLt) c
    exact ⟨w, mem_filter.mpr ⟨mem_univ _, Fin.ext ((sym _ _).trans k), Fin.ext h⟩⟩

/-! ### Masses -/

/-- The `s`-edges between the shells `k` and `j` of `x`, counted from the shell `k`. -/
def mass (s : Color) (x : X) (k j : Color) : ℕ := ∑ y ∈ ball R x k, cnt R s x y j

theorem mass_symmetric (sym : ∀ u v, R.L u v = R.L v u) (s : Color) (x : X) (k j : Color) :
    mass R s x k j = mass R s x j k :=
  exchange (fun y => ball R y s) _ _ (fun u v => by simp [mem_ball, sym u v])

theorem mass_sum (rank : C.k = 5) (s : Color) (five : ∀ y, (ball R y s).card = 5) (x : X)
    (k : Color) : (∑ j, mass R s x k j) = 5 * (ball R x k).card := by
  simp only [mass, sum_comm (s := univ) (t := ball R x k), total R rank, five, sum_const,
    Nat.nsmul_eq_mul, Nat.mul_comm]

theorem mass_bounds (s : Color) (x : X) (k j : Color) (lo hi : ℕ)
    (each : ∀ y ∈ ball R x k, lo ≤ cnt R s x y j ∧ cnt R s x y j ≤ hi) :
    (ball R x k).card * lo ≤ mass R s x k j ∧ mass R s x k j ≤ (ball R x k).card * hi := by
  have a := sum_le_sum (fun y hy => (each y hy).1)
  have b := sum_le_sum (fun y hy => (each y hy).2)
  simpa only [sum_const, Nat.nsmul_eq_mul, mass] using And.intro a b

theorem zero_cap (s : Color) (x y : X) : cnt R s x y 0 ≤ 1 :=
  (card_le_card (inter_subset_right (s₁ := ball R y s) (s₂ := ball R x 0))).trans_eq
    (shell_zero R x)

theorem mass_even (sym : ∀ u v, R.L u v = R.L v u) (s k : Color) (nonzero : s.val ≠ 0) (x : X) :
    Even (mass R s x k k) := by
  let M := ball R x k
  let G : SimpleGraph (↥M) := {
    Adj := fun u v => R.L u.val v.val = s.val
    symm := ⟨fun {_ _} h => (sym _ _).trans h⟩
    loopless := ⟨fun v h => nonzero (h.symm.trans ((R.eq_zero_iff _ _).2 rfl))⟩ }
  have deg (y : ↥M) : G.degree y = cnt R s x y.val k := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    let A := univ.filter fun z : ↥M => R.L y.val z.val = s.val
    have same : A.image Subtype.val = ball R y.val s ∩ M := by
      ext z
      constructor
      · intro h
        obtain ⟨w, hw, rfl⟩ := mem_image.mp h
        exact mem_inter.mpr ⟨(mem_ball _ _ _ _).2 (mem_filter.mp hw).2, w.property⟩
      · intro h
        obtain ⟨a, b⟩ := mem_inter.mp h
        exact mem_image.mpr ⟨⟨z, b⟩, mem_filter.mpr ⟨mem_univ _, (mem_ball _ _ _ _).1 a⟩, rfl⟩
    have h := card_image_of_injective A Subtype.val_injective
    rw [same] at h
    exact h.symm
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [deg] at h
  refine ⟨G.edgeFinset.card, ?_⟩
  change (∑ y ∈ M, cnt R s x y k) = _
  rw [← Finset.sum_attach M (fun z : X => cnt R s x z k)]
  change (∑ y : ↥M, cnt R s x y.val k) = _
  rw [h, two_mul]

/-! ### Regular graphs of degree five -/

omit [Fintype X] in
/-- Ten incidences into a five-point set `U` force a perfect matching on `M` if every point of
`M` with two neighbours in `U` has one neighbour in `M`; so `M` has at least six points. -/
theorem six (N : X → Finset X) (U M : Finset X)
    (sym : ∀ x y, x ∈ N y ↔ y ∈ N x) (loop : ∀ y, y ∉ N y) (five : U.card = 5)
    (near : ∀ y ∈ U, (N y ∩ M).card = 2)
    (mid : ∀ y ∈ M, (N y ∩ U).card ≤ 2 ∧ ((N y ∩ U).card = 2 → (N y ∩ M).card = 1)) :
    6 ≤ M.card := by
  have mass : ∑ y ∈ M, (N y ∩ U).card = 10 := by
    rw [← exchange N U M sym, sum_congr rfl near, sum_const, Nat.nsmul_eq_mul, five]
  have up := sum_le_sum (fun y hy => (mid y hy).1)
  simp only [mass, sum_const, Nat.nsmul_eq_mul] at up
  by_contra! small
  have eq : M.card = 5 := by omega
  have full (y : X) (hy : y ∈ M) : (N y ∩ U).card = 2 := by
    by_contra ne
    have lt := sum_lt_sum (fun v hv => (mid v hv).1) ⟨y, hy, lt_of_le_of_ne (mid y hy).1 ne⟩
    simp only [mass, sum_const, Nat.nsmul_eq_mul, eq] at lt
    omega
  let G : SimpleGraph (↥M) := {
    Adj := fun u v => v.val ∈ N u.val
    symm := ⟨fun {_ _} h => (sym _ _).1 h⟩
    loopless := ⟨fun v => loop v.val⟩ }
  have degree (y : ↥M) : G.degree y = 1 := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    change (univ.filter fun z : ↥M => z.val ∈ N y.val).card = 1
    let A := univ.filter fun z : ↥M => z.val ∈ N y.val
    have same : A.image Subtype.val = N y.val ∩ M := by
      ext z
      simp [A, and_comm]
    have h := card_image_of_injective A Subtype.val_injective
    rw [same] at h
    exact h.symm.trans ((mid y.val y.property).2 (full _ y.property))
  have ev := G.even_card_odd_degree_vertices
  simp only [degree, show Odd (1 : ℕ) from by decide, filter_true, card_univ, Fintype.card_coe,
    eq] at ev
  obtain ⟨t, h⟩ := ev
  omega

/-- In a regular graph of degree five, if every neighbour of `x` has two neighbours in `M` and
every other point one, then `|X| + 4 ≤ 5 * |M|`. -/
theorem cover (N : X → Finset X) (M : Finset X) (x : X)
    (sym : ∀ u v, u ∈ N v ↔ v ∈ N u) (loop : x ∉ N x) (five : ∀ v, (N v).card = 5)
    (near : ∀ y ∈ N x, (N y ∩ M).card = 2) (pos : ∀ y, y ≠ x → 0 < (N y ∩ M).card) :
    Fintype.card X + 4 ≤ 5 * M.card := by
  have point (y : X) :
      1 + (if y ∈ N x then 1 else 0) ≤ (N y ∩ M).card + (if y = x then 1 else 0) := by
    by_cases h : y = x
    · subst y
      simp [loop]
    · by_cases g : y ∈ N x
      · simp [h, g, near _ g]
      · simp only [h, g, ite_false, add_zero]
        exact pos y h
  have z := sum_le_sum (s := univ) (fun y _ => point y)
  simp only [sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, Nat.mul_one,
    sum_in N sym five M] at z
  have nx : (∑ y : X, if y ∈ N x then 1 else 0) = (N x).card := by
    rw [← Finset.card_filter]
    simp
  have self : (∑ y : X, if y = x then 1 else 0) = 1 := by simp
  rw [nx, five, self] at z
  omega

end StarFlow

end Cslib.RelationAlgebra
