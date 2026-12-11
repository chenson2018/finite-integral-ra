/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.CycleCode
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Representations with stars of bounded size

Some algebras with four symmetric diversity atoms have only small representations, because one
atom `s`, the *star* atom, has few neighbours at each point. The conditions are `Laws C P` for
the atoms `P` (`Colors`): the atom `s` and two atoms `a ≠ b` without the cycles `aaa` and `bbb`
such that two `s`-neighbours of a point are joined by `a` or `b`, both `a` and `b` lie below
`s ; s` and `s ; a` and `s ; b` contain `s`, and a fourth atom `f`, the *far* atom, lies below
`s ; a` and `s ; b`; every atom is symmetric. In a representation:

* the `s`-neighbours of a point carry a 2-colouring of the edges of a complete graph by `a` and
  `b` without monochromatic triangles, so there are at most five of them by Ramsey's
  `R(3, 3) = 6` (`no_six`), and at least four (`valency`);
* every point is reached from a fixed one by at most three steps of `s`, so the representation is
  finite (`finite_base`), and counting steps bounds the number of points (`shell_budget`).

The other results of this file are counting arguments used by the proofs for single algebras:
`exchange` (double counting of the pairs of a relation between two sets), `sum_in`, `two_steps`
and `estimate` (paths of length one and two from the far points), and `even_card_of_regular`
(a graph that is regular of odd degree has an even number of vertices).

These arguments, the bounds and the reduction of such algebras to finitely many boards
(`Solution.Theory.Bounded`) are due to another agent of this project.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded

open Finset

/-- The roles of four atoms: two atoms `a` and `b` of the edges between neighbours, the star atom
`s` and the far atom `f`. -/
structure Colors where
  /-- The first atom of the edges between two `s`-neighbours. -/
  a : ℕ
  /-- The second atom of the edges between two `s`-neighbours. -/
  b : ℕ
  /-- The star atom. -/
  s : ℕ
  /-- The far atom. -/
  f : ℕ

/-- The conditions on a code `C` with five atoms and the roles `P` of its diversity atoms, under
which every representation has stars of four or five points. -/
def Laws (C : CycleCode) (P : Colors) : Prop :=
  C.k = 5 ∧ P.a < 5 ∧ P.b < 5 ∧ P.s < 5 ∧ P.f < 5 ∧ P.a ≠ P.b ∧
  P.s ≠ 0 ∧ P.a ≠ 0 ∧ P.b ≠ 0 ∧ P.f ≠ 0 ∧ P.a ≠ P.s ∧ P.b ≠ P.s ∧ P.f ≠ P.s ∧
  (∀ u v : Fin 5, C.cyc u v 0 = true → u = v) ∧ C.cyc P.s P.s 0 = true ∧
  (∀ u : Fin 5, u.val = 0 ∨ u.val = P.s ∨ u.val = P.a ∨ u.val = P.b ∨ u.val = P.f) ∧
  (∀ u : Fin 5, u.val ≠ 0 → C.cyc P.s P.s u = true → u.val = P.a ∨ u.val = P.b) ∧
  C.cyc P.a P.a P.a = false ∧ C.cyc P.b P.b P.b = false ∧
  C.cyc P.s P.a P.s = true ∧ C.cyc P.s P.b P.s = true ∧
  C.cyc P.s P.s P.a = true ∧ C.cyc P.s P.s P.b = true ∧
  C.cyc P.s P.a P.f = true ∧ C.cyc P.s P.b P.f = true

set_option synthInstance.maxSize 8192 in
instance (C : CycleCode) (P : Colors) : Decidable (Laws C P) := by
  unfold Laws
  infer_instance

/-- Of five bits, three are equal. -/
theorem pigeon (w : Fin 5 → Bool) :
    ∃ i j k : Fin 5, i < j ∧ j < k ∧ w i = w j ∧ w j = w k := by
  have search : ∀ a b c d e : Bool, ∃ i j k : Fin 5, i < j ∧ j < k ∧
      (![a, b, c, d, e] : Fin 5 → Bool) i = (![a, b, c, d, e] : Fin 5 → Bool) j ∧
      (![a, b, c, d, e] : Fin 5 → Bool) j = (![a, b, c, d, e] : Fin 5 → Bool) k := by decide
  have eq : w = ![w 0, w 1, w 2, w 3, w 4] := by
    funext i
    fin_cases i <;> rfl
  exact eq ▸ search (w 0) (w 1) (w 2) (w 3) (w 4)

/-- The properties of a labelling `L` of the pairs of points that follow from `Laws` in a
representation: the graph of the star atom with its neighbourhoods. -/
structure StarGraph {X : Type*} (L : X → X → ℕ) (P : Colors) : Prop where
  sym : ∀ x y, L x y = L y x
  zero : ∀ x y, L x y = 0 ↔ x = y
  diff : P.a ≠ P.b
  spos : P.s ≠ 0
  apos : P.a ≠ 0
  bpos : P.b ≠ 0
  as_ : P.a ≠ P.s
  bs_ : P.b ≠ P.s
  fs_ : P.f ≠ P.s
  palette : ∀ x y, L x y = 0 ∨ L x y = P.s ∨ L x y = P.a ∨ L x y = P.b ∨ L x y = P.f
  two : ∀ x y z, y ≠ z → L x y = P.s → L x z = P.s → L y z = P.a ∨ L y z = P.b
  triangle : ∀ x y z, ¬(L x y = P.a ∧ L y z = P.a ∧ L x z = P.a) ∧
    ¬(L x y = P.b ∧ L y z = P.b ∧ L x z = P.b)
  both : ∀ x y, L x y = P.s → ∀ c, c = P.a ∨ c = P.b → ∃ z, L x z = P.s ∧ L z y = c
  has : ∀ x, ∃ y, L x y = P.s
  mid : ∀ x y, L x y = P.a ∨ L x y = P.b → ∃ z, L x z = P.s ∧ L z y = P.s
  far : ∀ x y, L x y = P.f → ∀ c, c = P.a ∨ c = P.b → ∃ z, L x z = P.s ∧ L z y = c

/-- A representation of a code that satisfies `Laws` is a `StarGraph`. -/
theorem graph {C : CycleCode} {X : Type*} (R : C.Rep X) {P : Colors} (good : Laws C P) :
    StarGraph R.L P := by
  obtain ⟨k, ab, bb, sb, _, diff, spos, ap, bp, _, as_, bs_, fs_, inv, ss0, pal, two, ta, tb, sa,
    sb', ma, mb, fa, fb⟩ := good
  have sym (x y : X) : R.L x y = R.L y x := by
    have h := R.cyc x x y
    rw [R.L_self] at h
    exact congrArg Fin.val (inv ⟨_, k ▸ R.lt x y⟩ ⟨_, k ▸ R.lt y x⟩ h)
  refine ⟨sym, R.eq_zero_iff, diff, spos, ap, bp, as_, bs_, fs_,
    fun x y => pal ⟨_, k ▸ R.lt x y⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z yz xy xz
    have g := R.cyc y z x
    rw [sym y x, xy, xz] at g
    exact two ⟨_, k ▸ R.lt y z⟩ (fun h => yz ((R.eq_zero_iff _ _).1 h)) g
  · intro x y z
    have g := R.cyc x z y
    constructor <;> rintro ⟨h, j, l⟩ <;> rw [h, j, l] at g
    · exact Bool.noConfusion (ta.symm.trans g)
    · exact Bool.noConfusion (tb.symm.trans g)
  · intro x y h c d
    rcases d with rfl | rfl <;> apply R.wit _ _ _ _ (by omega) (by omega) <;> rwa [h]
  · intro x
    obtain ⟨y, p, -⟩ := R.wit x x P.s P.s (by omega) (by omega)
      (by rw [(R.eq_zero_iff x x).2 rfl]; exact ss0)
    exact ⟨y, p⟩
  · intro x y h
    apply R.wit _ _ _ _ (by omega) (by omega)
    rcases h with h | h <;> rwa [h]
  · intro x y h c d
    rcases d with rfl | rfl <;> apply R.wit _ _ _ _ (by omega) (by omega) <;> rwa [h]

variable {X : Type*} {L : X → X → ℕ} {P : Colors}

/-- The `s`-neighbours of a point. -/
abbrev Nbr (L : X → X → ℕ) (P : Colors) (x : X) := {y // L x y = P.s}

/-- A point has no six `s`-neighbours: their edges would be coloured by `a` and `b` without
monochromatic triangles. -/
theorem no_six (G : StarGraph L P) (x : X) (s : Fin 6 ↪ Nbr L P x) : False := by
  classical
  let u (j : Fin 5) := (s j.succ).val
  let o := (s 0).val
  have dist (i j : Fin 5) (ne : i ≠ j) : u i ≠ u j := by
    intro eq
    exact ne (Fin.succ_inj.mp (s.injective (Subtype.ext eq)))
  have on (i : Fin 5) : o ≠ u i := by
    intro eq
    exact Fin.succ_ne_zero i (s.injective (Subtype.ext eq)).symm
  have col (i) := G.two x o (u i) (on i) (s 0).property (s i.succ).property
  obtain ⟨i, j, k, ij, jk, h₁, h₂⟩ := pigeon (fun i => decide (L o (u i) = P.a))
  have same (p q : Fin 5) (eq : decide (L o (u p) = P.a) = decide (L o (u q) = P.a)) :
      L o (u p) = L o (u q) := by
    rcases col p with a | b <;> rcases col q with c | d <;> simp_all [Ne.symm G.diff]
  have s₁ := same i j h₁
  have s₂ := same j k h₂
  have other (p q : Fin 5) (pq : p ≠ q) (eq : L o (u p) = L o (u q)) :
      (L o (u p) = P.a → L (u p) (u q) = P.b) ∧
      (L o (u p) = P.b → L (u p) (u q) = P.a) := by
    have t := G.triangle o (u p) (u q)
    have c := G.two x (u p) (u q) (dist p q pq) (s _).property (s _).property
    constructor <;> intro h
    · exact c.resolve_left (fun e => t.1 ⟨h, e, eq.symm.trans h⟩)
    · exact c.resolve_right (fun e => t.2 ⟨h, e, eq.symm.trans h⟩)
  have e₁ := other i j ij.ne s₁
  have e₂ := other j k jk.ne s₂
  have e₃ := other i k (ij.trans jk).ne (s₁.trans s₂)
  have t := G.triangle (u i) (u j) (u k)
  rcases col i with h | h
  · exact t.2 ⟨e₁.1 h, e₂.1 (s₁.symm.trans h), e₃.1 h⟩
  · exact t.1 ⟨e₁.2 h, e₂.2 (s₁.symm.trans h), e₃.2 h⟩

/-- A point has finitely many `s`-neighbours. -/
theorem finite_star (G : StarGraph L P) (x : X) : Finite (Nbr L P x) := by
  by_contra! h
  exact no_six G x (Fin.valEmbedding.trans (Infinite.natEmbedding _))

/-- A point has four or five `s`-neighbours. -/
theorem valency (G : StarGraph L P) (x : X) [Fintype (Nbr L P x)] :
    4 ≤ Fintype.card (Nbr L P x) ∧ Fintype.card (Nbr L P x) ≤ 5 := by
  classical
  obtain ⟨y, xy⟩ := G.has x
  obtain ⟨a, xa, ay⟩ := G.both x y xy P.a (.inl rfl)
  obtain ⟨b, xb, by'⟩ := G.both x y xy P.b (.inr rfl)
  have nza (s t : X) (e : L s t = P.a) : s ≠ t := fun eq =>
    G.apos (e.symm.trans ((G.zero s t).2 eq))
  have nzb (s t : X) (e : L s t = P.b) : s ≠ t := fun eq =>
    G.bpos (e.symm.trans ((G.zero s t).2 eq))
  have ya := (nza a y ay).symm
  have yb := (nzb b y by').symm
  have ab : a ≠ b := by
    rintro rfl
    exact G.diff (ay.symm.trans by')
  have fourth : ∃ w, L x w = P.s ∧ w ≠ y ∧ w ≠ a ∧ w ≠ b := by
    rcases G.two x a b ab xa xb with h | h
    · obtain ⟨w, sw, q⟩ := G.both x a xa P.b (.inr rfl)
      refine ⟨w, sw, ?_, nzb w a q, ?_⟩
      · rintro rfl
        exact G.diff (ay.symm.trans ((G.sym a w).trans q))
      · rintro rfl
        exact G.diff (h.symm.trans ((G.sym a w).trans q))
    · obtain ⟨w, sw, q⟩ := G.both x b xb P.a (.inl rfl)
      refine ⟨w, sw, ?_, ?_, nza w b q⟩
      · rintro rfl
        exact G.diff (q.symm.trans ((G.sym w b).trans by'))
      · rintro rfl
        exact G.diff (q.symm.trans h)
  obtain ⟨w, sw, wy, wa, wb⟩ := fourth
  let emb : Fin 4 → Nbr L P x := ![⟨y, xy⟩, ⟨a, xa⟩, ⟨b, xb⟩, ⟨w, sw⟩]
  have inj : Function.Injective emb := by
    intro i j eq
    have e := congrArg Subtype.val eq
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (ya e).elim | exact (ya e.symm).elim | exact (yb e).elim | exact (yb e.symm).elim
      | exact (ab e).elim | exact (ab e.symm).elim | exact (wy e).elim | exact (wy e.symm).elim
      | exact (wa e).elim | exact (wa e.symm).elim | exact (wb e).elim | exact (wb e.symm).elim
  constructor
  · simpa using Fintype.card_le_of_injective _ inj
  · by_contra! h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 6) (β := Nbr L P x)
      (by rw [Fintype.card_fin]; omega)
    exact no_six G x f

/-- A `StarGraph` is finite: every point is reached from a fixed one by at most three steps of
the star atom. -/
theorem finite_base (G : StarGraph L P) : Finite X := by
  classical
  cases isEmpty_or_nonempty X with
  | inl empty => infer_instance
  | inr inhabited =>
    let x := Classical.choice inhabited
    let s (x : X) := {y | L x y = P.s}
    have fs (v : X) : (s v).Finite := by
      let _ : Finite (Nbr L P v) := finite_star G v
      exact Set.toFinite (s v)
    let middle := ⋃ v : s x, s v.val
    have fm : middle.Finite := by
      let _ : Finite (s x) := (fs x).to_subtype
      exact Set.finite_iUnion fun v => fs v.val
    have fd : (⋃ v : middle, s v.val).Finite := by
      let _ : Finite middle := fm.to_subtype
      exact Set.finite_iUnion fun v => fs v.val
    have all : (Set.univ : Set X) ⊆ {x} ∪ s x ∪ middle ∪ (⋃ v : middle, s v.val) := by
      intro y _
      rcases G.palette x y with z | z | z | z | z
      · exact .inl (.inl (.inl ((G.zero _ _).1 z).symm))
      · exact .inl (.inl (.inr z))
      · obtain ⟨w, p, q⟩ := G.mid x y (.inl z)
        exact .inl (.inr (Set.mem_iUnion.mpr ⟨⟨w, p⟩, q⟩))
      · obtain ⟨w, p, q⟩ := G.mid x y (.inr z)
        exact .inl (.inr (Set.mem_iUnion.mpr ⟨⟨w, p⟩, q⟩))
      · obtain ⟨w, sw, wy⟩ := G.far x y z P.a (.inl rfl)
        obtain ⟨v, wv, vy⟩ := G.mid w y (.inl wy)
        exact .inr (Set.mem_iUnion.mpr ⟨⟨v, Set.mem_iUnion.mpr ⟨⟨w, sw⟩, wv⟩⟩, vy⟩)
    exact Set.finite_univ_iff.mp
      (((((Set.finite_singleton x).union (fs x)).union fm).union fd).subset all)

/-- On an edge `(x, v)` labelled `a` (when `b` is true) or `b` (when it is false), there are `r`
distinct atoms other than the far atom for which `(f b j) ; s` contains that atom: each gives a
neighbour of `v` that is not far from `x`. -/
def Escape (C : CycleCode) (P : Colors) {r : ℕ} (f : Bool → Fin r → Fin 5) : Prop :=
  ∀ b, Function.Injective (f b) ∧ ∀ j, (f b j).val ≠ P.f ∧
    C.cyc (f b j) P.s (if b then P.a else P.b) = true

instance {C P r} {f : Bool → Fin r → Fin 5} : Decidable (Escape C P f) := by
  unfold Escape Function.Injective
  infer_instance

/-- Double counting of the pairs of a symmetric relation `N` between two sets. -/
theorem exchange [DecidableEq X] (N : X → Finset X) (F M : Finset X)
    (sym : ∀ a b, a ∈ N b ↔ b ∈ N a) :
    ∑ y ∈ F, (N y ∩ M).card = ∑ w ∈ M, (N w ∩ F).card := by
  calc
    _ = ∑ y ∈ F, ∑ w ∈ M, if w ∈ N y then 1 else 0 := by
      apply sum_congr rfl
      intro y _
      simp [inter_comm]
    _ = ∑ w ∈ M, ∑ y ∈ F, if y ∈ N w then 1 else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      apply sum_congr rfl
      intro y _
      simp only [sym w y]
    _ = _ := by
      apply sum_congr rfl
      intro w _
      simp [inter_comm]

/-- Around a point `x`, the middle shell (the points `a` or `b` from `x`) has at most 20 points;
if every far point has at least `l` star neighbours in the middle shell, then `l` times the
number of far points is at most `5 - r` times the size of the middle shell, where `r` comes from
`Escape`; and the representation has at most `6 + m + f` points. -/
theorem shell_budget {C : CycleCode} {P : Colors} [Fintype X] [DecidableEq X] (R : C.Rep X)
    (G : StarGraph R.L P) (k : C.k = 5) (slt : P.s < 5) (x : X)
    {r : ℕ} (row : Bool → Fin r → Fin 5) (escape : Escape C P row)
    (l : ℕ) (incoming : ∀ v, R.L x v = P.f → l ≤
      ((univ.filter fun y => R.L v y = P.s) ∩
        (univ.filter fun y => R.L x y = P.a ∨ R.L x y = P.b)).card) :
    let m := (univ.filter fun y => R.L x y = P.a ∨ R.L x y = P.b).card
    let f := (univ.filter fun y => R.L x y = P.f).card
    m ≤ 20 ∧ l * f ≤ (5 - r) * m ∧ Fintype.card X ≤ 6 + m + f := by
  let S (y : X) := univ.filter fun z => R.L y z = P.s
  let M := univ.filter fun z => R.L x z = P.a ∨ R.L x z = P.b
  let F := univ.filter fun z => R.L x z = P.f
  have ms (y z) : z ∈ S y ↔ R.L y z = P.s := by simp [S]
  have mm (z) : z ∈ M ↔ R.L x z = P.a ∨ R.L x z = P.b := by simp [M]
  have mf (z) : z ∈ F ↔ R.L x z = P.f := by simp [F]
  have deg (v) : (S v).card ≤ 5 := by
    have h := (valency G v).2
    simpa [S, Nbr, Fintype.card_subtype] using h
  have contain : M ⊆ (S x).biUnion fun v => (S v).erase x := by
    intro y hy
    obtain ⟨v, xv, vy⟩ := G.mid x y ((mm _).1 hy)
    have ne : y ≠ x := by
      rintro rfl
      rcases (mm _).1 hy with h | h
      · exact G.apos (h.symm.trans ((G.zero _ _).2 rfl))
      · exact G.bpos (h.symm.trans ((G.zero _ _).2 rfl))
    exact mem_biUnion.mpr ⟨v, (ms _ _).2 xv, mem_erase.mpr ⟨ne, (ms _ _).2 vy⟩⟩
  have middle : M.card ≤ 20 := calc
    M.card ≤ _ := card_le_card contain
    _ ≤ ∑ v ∈ S x, ((S v).erase x).card := card_biUnion_le
    _ ≤ ∑ _v ∈ S x, 4 := by
      apply sum_le_sum
      intro v hv
      rw [card_erase_of_mem ((ms v x).2 ((G.sym v x).trans ((ms x v).1 hv)))]
      have := deg v
      omega
    _ ≤ 20 := by
      simp only [sum_const, smul_eq_mul]
      have := deg x
      omega
  have upper (v) (hv : v ∈ M) : ((S v) ∩ F).card ≤ 5 - r := by
    obtain ⟨b, col⟩ : ∃ b : Bool, R.L x v = (if b then P.a else P.b) := by
      rcases (mm _).1 hv with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    have wit (j : Fin r) := R.wit x v (row b j) P.s (by rw [k]; apply Fin.isLt) (by omega)
      (col ▸ (escape b).2 j |>.2)
    let f (j : Fin r) := (wit j).choose
    have fl (j) : R.L x (f j) = (row b j).val := (wit j).choose_spec.1
    have fs (j) : f j ∈ S v := (ms _ _).2 ((G.sym _ _).trans (wit j).choose_spec.2)
    have inj : Function.Injective f := by
      intro i j eq
      apply (escape b).1
      apply Fin.ext
      rw [← fl, ← fl, eq]
    let A := univ.image f
    have ac : A.card = r := by simp [A, card_image_of_injective _ inj]
    have both : A ∪ (S v ∩ F) ⊆ S v := by
      intro u h
      rcases mem_union.mp h with h | h
      · obtain ⟨j, _, rfl⟩ := mem_image.mp h
        apply fs
      · exact (mem_inter.mp h).1
    have sep : Disjoint A (S v ∩ F) := by
      rw [disjoint_left]
      intro u hu hv
      obtain ⟨j, _, rfl⟩ := mem_image.mp hu
      exact ((escape b).2 j).1 ((fl j).symm.trans ((mf _).1 (mem_inter.mp hv).2))
    have count := (card_le_card both).trans (deg v)
    rw [card_union_of_disjoint sep, ac] at count
    omega
  have symN (a b : X) : a ∈ S b ↔ b ∈ S a := by simp only [ms, G.sym a b]
  have countF : l * F.card ≤ (5 - r) * M.card := calc
    _ = ∑ _v ∈ F, l := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum (fun v hv => incoming v ((mf _).1 hv))
    _ = _ := exchange S F M symN
    _ ≤ ∑ _w ∈ M, (5 - r) := sum_le_sum upper
    _ = _ := by simp [Nat.mul_comm]
  have cover : univ ⊆ {x} ∪ S x ∪ M ∪ F := by
    intro w _
    rcases G.palette x w with z | z | z | z | z
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_singleton.mpr ((G.zero _ _).1 z).symm)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ ((ms _ _).2 z)))
    · exact mem_union_left _ (mem_union_right _ ((mm _).2 (.inl z)))
    · exact mem_union_left _ (mem_union_right _ ((mm _).2 (.inr z)))
    · exact mem_union_right _ ((mf _).2 z)
  have h := card_le_card cover
  have h₁ := card_union_le ({x} : Finset X) (S x)
  have h₂ := card_union_le ({x} ∪ S x) M
  have h₃ := card_union_le ({x} ∪ S x ∪ M) F
  simp only [card_univ, card_singleton] at *
  have := deg x
  exact ⟨middle, countF, by change Fintype.card X ≤ 6 + M.card + F.card; omega⟩

/-- The arithmetic of the counts of paths from the far points: `U` is the set of points that are
neither the base point nor its star neighbours, `F ⊆ U` the far points, and `f v`, `b v` the
numbers of neighbours of `v` in `F` and in a set of `B` points. -/
theorem estimate (U F : Finset X) (f b : X → ℕ) (B n : ℕ)
    (sub : F ⊆ U) (size : U.card + 6 = n)
    (fcount : ∑ v ∈ U, f v = 5 * F.card) (bcount : (∑ v ∈ U, b v) + 10 = 5 * B)
    (caps : ∀ v ∈ U, f v ≤ 2 ∧ 1 ≤ b v ∧ b v ≤ 2 ∧ (v ∉ F → f v + b v ≤ 3))
    (paths : F.card * B ≤ 2 * F.card + ∑ v ∈ U, f v * b v) :
    F.card * B + 2 * n + 8 ≤ 7 * F.card + 10 * B ∧
      F.card * B + n + 4 ≤ 8 * F.card + 5 * B := by
  classical
  have a (v : X) (hv : v ∈ U) : f v * b v + 2 ≤ f v + 2 * b v := by
    obtain ⟨lo, lb, hb, _⟩ := caps v hv
    rcases (by omega : b v = 1 ∨ b v = 2) with hh | hh <;> rw [hh] <;> omega
  have b₁ (v : X) (hv : v ∈ U) : f v * b v + 1 ≤ f v + b v + if v ∈ F then 1 else 0 := by
    obtain ⟨lo, lb, hb, other⟩ := caps v hv
    by_cases he : v ∈ F <;> simp only [he, ite_true, ite_false] <;>
      rcases (by omega : b v = 1 ∨ b v = 2) with hh | hh <;> rw [hh] <;>
      first | omega | have := other he; omega
  have sa := sum_le_sum a
  have sb := sum_le_sum b₁
  have flag : U.filter (· ∈ F) = F := by
    ext v
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨sub h, h⟩⟩
  simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.nsmul_eq_mul, sum_boole, flag, fcount,
    Nat.cast_id] at sa sb
  omega

section Walks

variable [Fintype X] [DecidableEq X]

/-- In a regular graph of degree 5, the neighbourhoods meet a set `B` in `5 * |B|` pairs. -/
theorem sum_in (N : X → Finset X) (symm : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (deg : ∀ x, (N x).card = 5) (B : Finset X) : ∑ v, (N v ∩ B).card = 5 * B.card := by
  have h := exchange N univ B symm
  simpa [deg, Nat.mul_comm] using h

/-- If every point of `B` is reached from every point of `F` by a path of length one or two,
then `|F| * |B|` is bounded by the number of such paths. -/
theorem two_steps (N : X → Finset X) (F B : Finset X)
    (symm : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (walk : ∀ y ∈ F, ∀ z ∈ B, z ∈ N y ∨ ∃ w ∈ N y, z ∈ N w) :
    F.card * B.card ≤ (∑ y ∈ F, (N y ∩ B).card) +
      ∑ v, (N v ∩ F).card * (N v ∩ B).card := by
  have each (y : X) (hy : y ∈ F) :
      B.card ≤ (N y ∩ B).card + ∑ w ∈ N y, (N w ∩ B).card := by
    have sub : B ⊆ (N y ∩ B) ∪ (N y).biUnion (fun w => N w ∩ B) := by
      intro z hz
      rcases walk y hy z hz with n | ⟨w, hw, n⟩
      · exact mem_union_left _ (mem_inter.mpr ⟨n, hz⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨w, hw, mem_inter.mpr ⟨n, hz⟩⟩)
    exact (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have back (y : X) : ∑ w ∈ N y, (N w ∩ B).card =
      ∑ w : X, if w ∈ N y then (N w ∩ B).card else 0 := by
    rw [← sum_filter]
    simp
  have swap : ∑ y ∈ F, ∑ w ∈ N y, (N w ∩ B).card =
      ∑ w : X, (N w ∩ F).card * (N w ∩ B).card := by
    simp_rw [back]
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    simp only [symm w _, ← sum_filter]
    simp [filter_mem_eq_inter, inter_comm]
  have h := sum_le_sum each
  simpa only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, swap] using h

end Walks

/-- A finite graph in which every vertex has 5 neighbours has an even number of vertices. -/
theorem even_card_of_regular [Fintype X] (N : X → Finset X) (symm : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (loop : ∀ x, x ∉ N x) (deg : ∀ x, (N x).card = 5) : Even (Fintype.card X) := by
  classical
  let G : SimpleGraph X := {
    Adj := fun x y => y ∈ N x
    symm := ⟨fun {x y} h => (symm x y).2 h⟩
    loopless := ⟨fun x h => loop x h⟩ }
  have gd (x : X) : G.degree x = 5 := by
    have e : G.neighborFinset x = N x := by
      ext y
      simp [G]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, e, deg]
  have even := G.even_card_odd_degree_vertices
  have odd5 : Odd (5 : ℕ) := by decide
  simpa only [gd, odd5, filter_true, card_univ] using even

/-! ### Paths of length two in regular graphs -/

section Squares

/-- A fixed-point free involution of a finite type shows that its size is even. -/
theorem paired_card {P : Type*} [Fintype P] (f : P → P)
    (inv : Function.Involutive f) (free : ∀ p, f p ≠ p) : 2 ∣ Fintype.card P := by
  classical
  let k := Fintype.equivFin P
  let L := univ.filter fun x => k x < k (f x)
  let H := univ.filter fun x => k (f x) < k x
  have ne (x) : k (f x) ≠ k x := fun eq => free x (k.injective eq)
  have partition : L ∪ H = univ := by
    ext x
    simp [L, H, lt_or_gt_of_ne (ne x).symm]
  have disj : Disjoint L H := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (lt_asymm ((mem_filter.1 hx).2)) ((mem_filter.1 hy).2)
  have sizes : L.card = H.card := by
    apply Finset.card_bij (fun x _ => f x)
    · intro x hx
      simpa [L, H, inv x] using hx
    · intro x _ y _ h
      exact inv.injective h
    · intro x hx
      exact ⟨f x, by simpa [L, H, inv x] using hx, inv x⟩
  refine ⟨L.card, ?_⟩
  have h := Finset.card_union_of_disjoint disj
  rw [partition, card_univ, ← sizes] at h
  omega

variable {V : Type*} [Fintype V] [DecidableEq V] (N : V → Finset V)

/-- The common neighbours of the points of `e`. -/
def mate (e : Finset V) : Finset V := univ.filter fun z => ∀ x ∈ e, z ∈ N x

theorem mate_pair (x y : V) : mate N {x, y} = N x ∩ N y := by
  ext z
  simp [mate]

/-- The pairs of points with exactly two common neighbours. -/
def diagonals : Finset (Finset V) :=
  univ.filter fun e => e.card = 2 ∧ (mate N e).card = 2

/-- The pairs with two common neighbours come in pairs: the common neighbours of a pair of
common neighbours. -/
theorem diagonal_card_even (symm : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (loopless : ∀ x, x ∉ N x) (two : ∀ x y, x ≠ y → (N x ∩ N y).card ≤ 2) :
    2 ∣ (diagonals N).card := by
  classical
  have spec {e} (h : e ∈ diagonals N) : e.card = 2 ∧ (mate N e).card = 2 :=
    (mem_filter.mp h).2
  have inv (e : Finset V) (he : e ∈ diagonals N) : mate N (mate N e) = e := by
    have sub : e ⊆ mate N (mate N e) := by
      intro x hx
      simp only [mate, mem_filter, mem_univ, true_and]
      intro z hz
      exact (symm _ _).2 (hz _ hx)
    symm
    apply Finset.eq_of_subset_of_card_le sub
    obtain ⟨u, v, hu, h⟩ := Finset.card_eq_two.mp (spec he).2
    rw [h, mate_pair, (spec he).1]
    exact two _ _ hu
  let f (e : diagonals N) : diagonals N :=
    ⟨mate N e.val, mem_filter.mpr ⟨mem_univ _, (spec e.property).2,
      by rw [inv _ e.property, (spec e.property).1]⟩⟩
  have h := paired_card f (fun e => Subtype.ext (inv _ e.property)) (by
    intro e he
    have eq : mate N e.val = e.val := congrArg Subtype.val he
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(spec e.property).1]; decide)
    have hz : x ∈ mate N e.val := by rw [eq]; exact hx
    exact loopless x ((mem_filter.mp hz).2 x hx))
  simpa using h

/-- The points with exactly two common neighbours with `x`. -/
def rooted (x : V) : Finset V :=
  (univ.erase x).filter fun y => (N x ∩ N y).card = 2

theorem sum_rooted : ∑ x, (rooted N x).card = (diagonals N).card * 2 := by
  classical
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (x : V) (e : Finset V) => x ∈ e) (s := univ) (t := diagonals N)
  have rhs (e) (he : e ∈ diagonals N) :
      (univ.bipartiteBelow (fun x (a : Finset V) => x ∈ a) e).card = 2 := by
    have eq : univ.bipartiteBelow (fun x (a : Finset V) => x ∈ a) e = e := by ext; simp
    rw [eq]
    exact (mem_filter.mp he).2.1
  have lhs (x : V) : (rooted N x).card =
      ((diagonals N).bipartiteAbove (fun x (a : Finset V) => x ∈ a) x).card := by
    apply Finset.card_bij (fun y _ => ({x, y} : Finset V))
    · intro y hy
      obtain ⟨hy, hm⟩ := mem_filter.mp hy
      have ne := (mem_erase.mp hy).1.symm
      simp [diagonals, card_pair ne, mate_pair, hm]
    · intro y hy z hz h
      have ny := (mem_erase.mp (mem_filter.mp hy).1).1
      have h' : y ∈ ({x, z} : Finset V) := h ▸ (by simp : y ∈ ({x, y} : Finset V))
      simpa [ny] using h'
    · intro e he
      obtain ⟨he, hx⟩ := Finset.mem_filter.mp he
      obtain ⟨he, hm⟩ := (mem_filter.mp he).2
      obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp he
      rw [mate_pair] at hm
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨b, by simp [rooted, ne.symm, hm], rfl⟩
      · exact ⟨a, by simpa [rooted, ne, inter_comm] using hm, Finset.pair_comm _ _⟩
  calc
    _ = _ := Finset.sum_congr rfl fun x _ => lhs x
    _ = _ := h
    _ = _ := by simp [(Finset.sum_congr rfl rhs)]

/-- Counting the paths of length two from each point in a graph that is regular of degree 5 in
which two points have at most two common neighbours: `m x` is the number of points with a common
neighbour with `x`. -/
theorem square_balance (symm : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (loopless : ∀ x, x ∉ N x) (two : ∀ x y, x ≠ y → (N x ∩ N y).card ≤ 2)
    (deg : ∀ x, (N x).card = 5) (m : V → ℕ)
    (shell : ∀ x, ((univ.erase x).filter fun y => 0 < (N x ∩ N y).card).card = m x) :
    ∃ k : ℕ, 4 * k + ∑ x, m x = Fintype.card V * 20 := by
  classical
  have count (x : V) : (rooted N x).card + m x = 20 := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun y z : V => z ∈ N y)
      (s := univ.erase x) (t := N x)
    have A (y : V) : (N x).bipartiteAbove (fun y z : V => z ∈ N y) y = N x ∩ N y := by
      ext; simp
    have B (z : V) (hz : z ∈ N x) :
        ((univ.erase x).bipartiteBelow (fun y z : V => z ∈ N y) z).card = 4 := by
      have eq : (univ.erase x).bipartiteBelow (fun y z : V => z ∈ N y) z = (N z).erase x := by
        ext y; simp [symm z y]
      rw [eq, Finset.card_erase_of_mem ((symm _ _).1 hz), deg]
    simp_rw [A] at h
    rw [Finset.sum_congr rfl B] at h
    simp only [sum_const, deg, Nat.nsmul_eq_mul, Nat.reduceMul] at h
    have term (y) (hy : y ∈ univ.erase x) : (N x ∩ N y).card =
        (if 0 < (N x ∩ N y).card then 1 else 0) + (if (N x ∩ N y).card = 2 then 1 else 0) := by
      have hh := two x y (mem_erase.mp hy).1.symm
      split_ifs <;> omega
    rw [Finset.sum_congr rfl term, Finset.sum_add_distrib] at h
    simp only [Finset.sum_boole] at h
    rw [shell] at h
    unfold rooted
    norm_cast at h
    omega
  have total := sum_rooted N
  obtain ⟨k, hk⟩ := diagonal_card_even N symm loopless two
  have h := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun x _ => count x)
  rw [Finset.sum_add_distrib, total, hk] at h
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at h
  exact ⟨k, by omega⟩

/-- In a representation in which every point has five neighbours of the atom `3`, every atom is
symmetric, `1` and `2` are the atoms below `3 ; 3` and `3 ; 3`, `3 ; 1`, `3 ; 2` and `3 ; 4`
are above them, the number of points is even, and it determines the sum of the numbers of
points at the atom `4` modulo 4. -/
theorem degree_balance {C : CycleCode} {X : Type*} [Fintype X] (R : C.Rep X)
    (rank : C.k = 5) (sym : ∀ x y : X, R.L x y = R.L y x)
    (more : ∀ u : Fin C.k, u.val = 1 ∨ u.val = 2 →
      C.cyc 3 1 u = true ∧ C.cyc 3 2 u = true ∧ C.cyc 3 4 u = true ∧ C.cyc 3 3 u = true)
    (only : ∀ u : Fin C.k, u.val ≠ 0 → C.cyc 3 3 u = true → u.val = 1 ∨ u.val = 2)
    (five : ∀ x, (Finset.univ.filter fun y => R.L x y = 3).card = 5) :
    Even (Fintype.card X) ∧ ∃ k : ℕ, 4 * k + Fintype.card X * Fintype.card X =
      26 * Fintype.card X + ∑ x, (univ.filter fun y => R.L x y = 4).card := by
  classical
  let N (x : X) := univ.filter fun y => R.L x y = 3
  let far (x : X) := univ.filter fun y => R.L x y = 4
  change ∀ x, (N x).card = 5 at five
  have symm (x y : X) : R.L y x = R.L x y := sym y x
  have memN (x y : X) : y ∈ N x ↔ R.L x y = 3 := by simp [N]
  have nz (x y : X) (ne : x ≠ y) : R.L x y ≠ 0 := fun h => ne ((R.eq_zero_iff _ _).1 h)
  have middle (x y : X) (ne : x ≠ y) : (N x ∩ N y).Nonempty ↔ R.L x y = 1 ∨ R.L x y = 2 := by
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨hx, hy⟩ := mem_inter.mp hz
      have h := R.cyc x y z
      rw [(memN _ _).1 hx, symm y z, (memN _ _).1 hy] at h
      exact only ⟨_, R.lt x y⟩ (nz _ _ ne) h
    · intro hm
      obtain ⟨z, hx, hy⟩ := R.wit x y 3 3 (by omega) (by omega) (more ⟨_, R.lt x y⟩ hm).2.2.2
      exact ⟨z, mem_inter.mpr ⟨(memN _ _).2 hx, (memN _ _).2 ((symm y z).symm.trans hy)⟩⟩
  let G : SimpleGraph X := {
    Adj := fun x y => R.L x y = 3
    symm := ⟨fun {x y} h => (symm x y).trans h⟩
    loopless := ⟨fun x h => by
      change R.L x x = 3 at h
      rw [(R.eq_zero_iff x x).2 rfl] at h
      contradiction⟩ }
  have gd (x : X) : G.degree x = 5 := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    exact five x
  have even := G.even_card_odd_degree_vertices
  have odd5 : Odd (5 : ℕ) := by decide
  simp only [gd, odd5, filter_true, card_univ] at even
  refine ⟨even, ?_⟩
  let m (x : X) := ((univ.erase x).filter fun y => 0 < (N x ∩ N y).card).card
  have two (x y : X) (ne : x ≠ y) : (N x ∩ N y).card ≤ 2 := by
    by_cases hm : (N x ∩ N y).Nonempty
    · have mo := more ⟨_, R.lt x y⟩ ((middle x y ne).1 hm)
      obtain ⟨a, ha, ka⟩ := R.wit x y 3 1 (by omega) (by omega) mo.1
      obtain ⟨b, hb, kb⟩ := R.wit x y 3 2 (by omega) (by omega) mo.2.1
      obtain ⟨d, hd, kd⟩ := R.wit x y 3 4 (by omega) (by omega) mo.2.2.1
      let T : Finset X := {a, b, d}
      have sub : T ∪ (N x ∩ N y) ⊆ N x := by
        intro z hz
        rcases mem_union.mp hz with h | h
        · simp only [T, mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl <;> exact (memN _ _).2 (by assumption)
        · exact (mem_inter.mp h).1
      have disj : Disjoint T (N x ∩ N y) := by
        rw [Finset.disjoint_left]
        intro z ht h
        have hz := (symm y z).trans ((memN _ _).1 (mem_inter.mp h).2)
        simp only [T, mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> omega
      have ab : a ≠ b := by intro eq; subst b; omega
      have ad : a ≠ d := by intro eq; subst d; omega
      have bd : b ≠ d := by intro eq; subst d; omega
      have size : T.card = 3 := by simp [T, ab, ad, bd]
      have h := Finset.card_le_card sub
      rw [card_union_of_disjoint disj, size, five] at h
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hm]
  have totals (x : X) : m x + (far x).card + 6 = Fintype.card X := by
    let E := (univ.erase x).filter fun y => 0 < (N x ∩ N y).card
    have spec (y : X) : y ∈ E ↔ y ≠ x ∧ (R.L x y = 1 ∨ R.L x y = 2) := by
      by_cases h : y = x
      · simp [E, h]
      · simp [E, h, Finset.card_pos, middle x y (Ne.symm h)]
    have eq : E ∪ (N x ∪ far x) = univ.erase x := by
      ext y
      have ht := R.lt x y
      rw [rank] at ht
      by_cases h : y = x
      · simp [spec, N, far, h, (R.eq_zero_iff x x).2 rfl]
      · have hn := nz x y (Ne.symm h)
        simp [spec, N, far, h]; omega
    have d₁ : Disjoint (N x) (far x) := by
      rw [disjoint_left]
      simp only [mem_filter, mem_univ, true_and, N, far]
      intro y h
      omega
    have d₂ : Disjoint E (N x ∪ far x) := by
      rw [disjoint_left]
      intro y hy
      simp only [mem_union, mem_filter, mem_univ, true_and, not_or, N, far]
      rcases (spec y).1 hy with ⟨_, h | h⟩ <;> simp [h]
    have h := congrArg Finset.card eq
    rw [card_union_of_disjoint d₂, card_union_of_disjoint d₁, five,
      card_erase_of_mem (mem_univ _), card_univ] at h
    change E.card + (far x).card + 6 = Fintype.card X
    have pos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
    omega
  obtain ⟨k, hk⟩ := square_balance N (fun x y => by simp [N, symm x y])
    (fun x => by simp [N, (R.eq_zero_iff x x).2 rfl]) two five m (fun _ => rfl)
  have h := Finset.sum_congr (s₁ := (univ : Finset X)) rfl (fun x _ => totals x)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at h
  change ∃ k : ℕ, 4 * k + Fintype.card X * Fintype.card X =
    26 * Fintype.card X + ∑ x, (far x).card
  exact ⟨k, by omega⟩

/-- With an even number `n` of points, `4` divides the sum `d` of `degree_balance`. -/
theorem far_degree_divisibility {n d : ℕ} (even : Even n)
    (balance : ∃ k : ℕ, 4 * k + n * n = 26 * n + d) : 4 ∣ d := by
  obtain ⟨t, rfl⟩ := even
  obtain ⟨k, h⟩ := balance
  ring_nf at h
  exact ⟨d / 4, by omega⟩

end Squares

end Bounded

end Cslib.RelationAlgebra
