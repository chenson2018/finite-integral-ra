/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997.Five
public import Solution.Theory.Bounded2997.SevenWalk
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# The far points of a representation of $2997_{3013}$

In a representation of $2997_{3013}$ every point has five `c`-neighbours
(`Solution.Theory.Bounded2997.Five`). This file bounds the far points of a point `x` (those at
the atom `d`) and the number of points:

* a far point has at most three `c`-neighbours among the far points and any other point at most
  two, and two far points are joined by a path of `c` of length at most two; counting these paths
  (`packing`) leaves at most twelve far points, not eleven (`not_eleven`: no cubic graph on eleven
  vertices), and twelve is excluded by counting the `c`-edges between the far points and the
  points at `a` or `b` (`far_bound`: at most ten);
* there are at most 36 points, and 36 would make the graph of `c` equitable from every point
  (`Solution.Theory.Bounded2997.SevenWalk`), which is impossible; the number of points is even
  (`degree_parity`), so it is at most 34 (`bound34`).

The argument is due to another agent of this project.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded2997

open Bounded Finset

/-- Paths of length zero, one and two between the points of `F`: a point `y` of `F` reaches at
most `6 + 2 r` points of `F`, where `r` is its number of neighbours in `F`; when `F` has twelve
points, each neighbour of `y` outside `F` has two neighbours in `F`. -/
theorem packing {X : Type*} [DecidableEq X] (N : X → Finset X) (F : Finset X)
    (symm : ∀ a b, a ∈ N b ↔ b ∈ N a)
    (degree : ∀ u, (N u).card ≤ 5)
    (inside : ∀ u ∈ F, (N u ∩ F).card ≤ 3)
    (outside : ∀ u ∉ F, (N u ∩ F).card ≤ 2)
    (short : ∀ y ∈ F, ∀ z ∈ F, y = z ∨ z ∈ N y ∨ ∃ w ∈ N y, z ∈ N w)
    (y : X) (hy : y ∈ F) :
    F.card ≤ 6 + 2 * (N y ∩ F).card ∧
    (F.card = 12 → ∀ w ∈ N y, w ∉ F → (N w ∩ F).card = 2) := by
  let r := (N y ∩ F).card
  let B (w : X) := (N w ∩ F).erase y
  let cost (w : X) := if w ∈ F then 2 else 1
  have cap (w) (hw : w ∈ N y) : (B w).card ≤ cost w := by
    have t : y ∈ N w ∩ F := mem_inter.mpr ⟨(symm w y).mp hw, hy⟩
    simp only [B, card_erase_of_mem t, cost]
    split
    · have := inside w (by assumption)
      omega
    · have := outside w (by assumption)
      omega
  have covers : F ⊆ {y} ∪ (N y ∩ F) ∪ (N y).biUnion B := by
    intro u hu
    rcases short y hy u hu with h | h | ⟨w, hw, uw⟩
    · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr h.symm))
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨h, hu⟩))
    · by_cases eq : u = y
      · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr eq))
      · exact mem_union_right _
          (mem_biUnion.mpr ⟨w, hw, mem_erase.mpr ⟨eq, mem_inter.mpr ⟨uw, hu⟩⟩⟩)
  have bound : F.card ≤ 1 + r + ∑ u ∈ N y, (B u).card := by
    have h := card_le_card covers
    have h₁ := card_union_le ({y} : Finset X) (N y ∩ F)
    have h₂ := card_union_le ({y} ∪ (N y ∩ F)) ((N y).biUnion B)
    have h₃ : ((N y).biUnion B).card ≤ ∑ u ∈ N y, (B u).card := card_biUnion_le
    simp only [card_singleton] at h₁
    dsimp [r]
    omega
  have cost_eq : ∑ u ∈ N y, cost u = (N y).card + r := by
    have eq (u : X) : cost u = 1 + if u ∈ F then 1 else 0 := by
      by_cases h : u ∈ F <;> simp [cost, h]
    simp [eq, sum_add_distrib, r]
  have sc := sum_le_sum cap
  have deg := degree y
  have ir : r ≤ 3 := inside y hy
  constructor
  · omega
  · intro sat w hw out
    by_contra! bad
    have wmem : y ∈ N w ∩ F := mem_inter.mpr ⟨(symm w y).mp hw, hy⟩
    have full := outside w out
    have strict : (B w).card < cost w := by
      simp only [B, cost, out, ite_false, card_erase_of_mem wmem]
      omega
    have := sum_lt_sum cap ⟨w, hw, strict⟩
    omega

/-- A set of eleven points in which every point has three neighbours does not exist. -/
theorem not_eleven {X : Type*} [DecidableEq X] (N : X → Finset X) (F : Finset X)
    (sym : ∀ a b, a ∈ N b ↔ b ∈ N a) (loop : ∀ x, x ∉ N x)
    (arr : ∀ y ∈ F, F.card ≤ 6 + 2 * (N y ∩ F).card ∧ (N y ∩ F).card ≤ 3) :
    F.card ≠ 11 := by
  intro card
  let G : SimpleGraph (↑F : Type _) := {
    Adj := fun u v => v.val ∈ N u.val
    symm := ⟨fun u v h => (sym v.val u.val).1 h⟩
    loopless := ⟨fun u => loop u⟩ }
  have d (u : ↑F) : G.degree u = 3 := by
    let e : G.neighborSet u ≃ (↑(N u.val ∩ F) : Type _) := {
      toFun := fun ⟨v, h⟩ => ⟨v.val, mem_inter.mpr ⟨h, v.property⟩⟩
      invFun := fun ⟨v, h⟩ => ⟨⟨v, (mem_inter.mp h).2⟩, (mem_inter.mp h).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    have eq := Fintype.card_congr e
    rw [Fintype.card_coe, SimpleGraph.card_neighborSet_eq_degree] at eq
    have h := arr u.val u.property
    omega
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [d, sum_const, card_univ, Fintype.card_coe, card, Nat.nsmul_eq_mul] at h
  omega

variable {X : Type} [Fintype X]

/-- The number of points is even, and `4` divides the sum of the numbers of far points. -/
theorem degree_parity (R : C.Rep X) :
    Even (Fintype.card X) ∧ 4 ∣ ∑ x, (shell R x 4).card := by
  have more : ∀ u : Fin C.k, u.val = 1 ∨ u.val = 2 →
      C.cyc 3 1 u = true ∧ C.cyc 3 2 u = true ∧ C.cyc 3 4 u = true ∧ C.cyc 3 3 u = true := by
    decide +kernel
  have only : ∀ u : Fin C.k, u.val ≠ 0 → C.cyc 3 3 u = true → u.val = 1 ∨ u.val = 2 := by
    decide +kernel
  obtain ⟨even, h⟩ := degree_balance R rfl (graph R laws).sym more only (degree_five R)
  exact ⟨even, far_degree_divisibility even h⟩

theorem cs (u : Fin 5) (h : u.val = 1 ∨ u.val = 2) (i : Fin 3) :
    C.cyc (i.val + 1) 3 u.val = true := by
  revert h u i
  decide +kernel

theorem ds (i : Fin 2) : C.cyc (i.val + 1) 3 4 = true := by
  revert i
  decide +kernel

/-- If `r ≤ 3` atoms `1, …, r` lie in `C.cyc i 3 (R.L x u)`, a point `u` has at most `5 - r`
`c`-neighbours in a set `V` of points not at these atoms from `x`. -/
theorem reserve_set [DecidableEq X] (R : C.Rep X) (x : X) (V : Finset X) (u : X) (r : ℕ)
    (lim : r ≤ 3)
    (avoid : ∀ y ∈ V, ∀ i : Fin r, R.L x y ≠ i.val + 1)
    (cycles : ∀ i : Fin r, C.cyc (i.val + 1) 3 (R.L x u) = true) :
    (shell R u 3 ∩ V).card + r ≤ 5 := by
  let G := graph R laws
  have wit (i : Fin r) := R.wit x u (i.val + 1) 3 (by change i.val + 1 < 5; omega)
    (by decide) (cycles i)
  let w (i : Fin r) := (wit i).choose
  have lab (i) : R.L x (w i) = i.val + 1 := (wit i).choose_spec.1
  have near (i) : w i ∈ shell R u 3 :=
    (mem_shell _ _ _ _).2 ((G.sym _ _).trans (wit i).choose_spec.2)
  have inj : Function.Injective w := by
    intro i j eq
    apply Fin.ext
    have h := (lab i).symm.trans ((congrArg (R.L x) eq).trans (lab j))
    omega
  let W := univ.image w
  have sub : (shell R u 3 ∩ V) ∪ W ⊆ shell R u 3 := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · exact (mem_inter.mp h).1
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      apply near
  have dis : Disjoint (shell R u 3 ∩ V) W := by
    rw [disjoint_left]
    intro z hz hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    exact avoid _ (mem_inter.mp hz).2 i (lab i)
  have h := (card_le_card sub).trans (star_le R u)
  simpa [card_union_of_disjoint dis, W, card_image_of_injective _ inj] using h

/-- A far point has at most three `c`-neighbours among the far points. -/
theorem inside_cap [DecidableEq X] (R : C.Rep X) (x u : X) (hu : u ∈ shell R x 4) :
    (shell R u 3 ∩ shell R x 4).card ≤ 3 := by
  have h := reserve_set R x (shell R x 4) u 2 (by decide)
    (fun y hy i => by
      have := (mem_shell _ _ _ _).1 hy
      have := i.isLt
      omega)
    (fun i => ((mem_shell _ _ _ _).1 hu) ▸ ds i)
  omega

/-- A point that is not far has at most two `c`-neighbours among the far points. -/
theorem outside_cap [DecidableEq X] (R : C.Rep X) (x u : X) (hu : u ∉ shell R x 4) :
    (shell R u 3 ∩ shell R x 4).card ≤ 2 := by
  by_cases h : R.L x u = 1 ∨ R.L x u = 2
  · have hh := reserve_set R x (shell R x 4) u 3 (by decide)
      (fun y hy i => by
        have := (mem_shell _ _ _ _).1 hy
        have := i.isLt
        omega)
      (cs ⟨_, R.lt x u⟩ h)
    omega
  · have empty : shell R u 3 ∩ shell R x 4 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨uy, fy⟩ := mem_inter.mp hy
      have t := R.cyc x y u
      rw [(mem_shell _ _ _ _).1 uy, (mem_shell _ _ _ _).1 fy] at t
      have ne₄ : R.L x u ≠ 4 := fun e => hu ((mem_shell _ _ _ _).2 e)
      have b : R.L x u < 5 := R.lt x u
      have either : R.L x u = 0 ∨ R.L x u = 3 := by omega
      rcases either with e | e <;> rw [e] at t <;> contradiction
    simp [empty]

/-- Two far points are joined by a path of `c` of length at most two. -/
theorem far_short (R : C.Rep X) (x y : X) (hy : y ∈ shell R x 4) (z : X) (hz : z ∈ shell R x 4) :
    y = z ∨ z ∈ shell R y 3 ∨ ∃ w ∈ shell R y 3, z ∈ shell R w 3 := by
  let G := graph R laws
  by_cases eq : y = z
  · exact .inl eq
  have nz := mt (R.eq_zero_iff y z).1 eq
  have notfar : R.L y z ≠ 4 := by
    intro h
    have t := R.cyc y z x
    rw [G.sym y x, (mem_shell _ _ _ _).1 hy, (mem_shell _ _ _ _).1 hz, h] at t
    contradiction
  by_cases near : R.L y z = 3
  · exact .inr (.inl ((mem_shell _ _ _ _).2 near))
  have b : R.L y z < 5 := R.lt y z
  obtain ⟨w, p, q⟩ := G.mid y z (by change R.L y z = 1 ∨ R.L y z = 2; omega)
  exact .inr (.inr ⟨w, (mem_shell _ _ _ _).2 p, (mem_shell _ _ _ _).2 q⟩)

/-- At most ten far points, at most 36 points, and with 36 points the graph of `c` is equitable
from `x`. -/
theorem analysis [DecidableEq X] (R : C.Rep X) (x : X) :
    (shell R x 4).card ≤ 10 ∧ Fintype.card X ≤ 36 ∧
      (Fintype.card X = 36 → Nonempty (Equitable (fun v => shell R v 3) x)) := by
  let G := graph R laws
  let N (u : X) := shell R u 3
  let F := shell R x 4
  let M := univ.filter fun y => R.L x y = 1 ∨ R.L x y = 2
  have nn (u v) : v ∈ N u ↔ R.L u v = 3 := by simp [N]
  have fm (u) : u ∈ F ↔ R.L x u = 4 := by simp [F]
  have mm (u) : u ∈ M ↔ R.L x u = 1 ∨ R.L x u = 2 := by simp [M]
  have sym (u v) : u ∈ N v ↔ v ∈ N u := by simp only [nn, G.sym v u]
  have deg (u) : (N u).card ≤ 5 := star_le R u
  have five (v) : (N v).card = 5 := degree_five R v
  have icap (u) (hu : u ∈ F) : (N u ∩ F).card ≤ 3 := inside_cap R x u hu
  have ocap (u) (hu : u ∉ F) : (N u ∩ F).card ≤ 2 := outside_cap R x u hu
  have short (y) (hy : y ∈ F) (z) (hz : z ∈ F) := far_short R x y hy z hz
  have pack := packing N F sym deg icap ocap short
  have total : Fintype.card X ≤ 6 + M.card + F.card := by
    have cover : univ ⊆ {x} ∪ N x ∪ M ∪ F := by
      intro y _
      have h : R.L x y < 5 := R.lt x y
      by_cases eq : x = y
      · simp [eq]
      · have := mt (R.eq_zero_iff x y).1 eq
        simp only [mem_union, mem_singleton, nn, mm, fm]
        omega
    have h := card_le_card cover
    have s₁ := card_union_le ({x} : Finset X) (N x)
    have s₂ := card_union_le ({x} ∪ N x) M
    have s₃ := card_union_le ({x} ∪ N x ∪ M) F
    simp only [card_univ, card_singleton] at *
    have := deg x
    omega
  have not12 (eq : F.card = 12) : False := by
    have lo (u) (hu : u ∈ M) : 2 ≤ (N u ∩ F).card := by
      obtain ⟨y, fy, yu⟩ := R.wit x u 4 3 (by decide) (by decide) (by
        rcases (mm _).1 hu with e | e <;> rw [e] <;> decide)
      have hy := (fm _).2 fy
      exact ((pack y hy).2 eq u ((nn _ _).2 yu) (by
        intro h
        have := (fm _).1 h
        rcases (mm _).1 hu with h | h <;> omega)).ge
    have hi (y) (hy : y ∈ F) : (N y ∩ M).card ≤ 2 := by
      have es : Disjoint (N y ∩ F) (N y ∩ M) := by
        rw [disjoint_left]
        intro u hu hv
        have := (fm _).1 (mem_inter.mp hu).2
        rcases (mm _).1 (mem_inter.mp hv).2 with h | h <;> omega
      have sub : (N y ∩ F) ∪ (N y ∩ M) ⊆ N y := union_subset inter_subset_left inter_subset_left
      have h := (card_le_card sub).trans (deg y)
      rw [card_union_of_disjoint es] at h
      have := (pack y hy).1
      omega
    have h₁ := sum_le_sum lo
    have h₂ := sum_le_sum hi
    rw [exchange N M F sym] at h₁
    simp only [sum_const, Nat.nsmul_eq_mul] at h₁ h₂
    have overlap : Disjoint F (N x) := by
      rw [disjoint_left]
      intro y hf hn
      have := (fm _).1 hf
      have := (nn _ _).1 hn
      omega
    have cap (u : X) (hu : u ∈ M) : (N u ∩ N x).card ≤ 1 := by
      have q := reserve_set R x (F ∪ N x) u 2 (by decide) (fun y hy i => by
          have := i.isLt
          rcases mem_union.mp hy with hf | hn
          · have := (fm _).1 hf
            omega
          · have := (nn _ _).1 hn
            omega)
        (fun i => cs ⟨_, R.lt x u⟩ ((mm _).1 hu) ⟨i.val, by have := i.isLt; omega⟩)
      change (N u ∩ (F ∪ N x)).card + 2 ≤ 5 at q
      rw [inter_union_distrib_left,
        card_union_of_disjoint (overlap.mono inter_subset_right inter_subset_right)] at q
      have := lo u hu
      omega
    have four (v : X) (hv : v ∈ N x) : 4 ≤ (N v ∩ M).card := by
      have sub : (N v).erase x ⊆ N v ∩ M := by
        intro y hy
        obtain ⟨ne, mem⟩ := mem_erase.mp hy
        have h := G.two v x y (Ne.symm ne) ((nn _ _).1 ((sym v x).mp hv)) ((nn _ _).1 mem)
        exact mem_inter.mpr ⟨mem, (mm _).2 h⟩
      have h := card_le_card sub
      rw [card_erase_of_mem ((sym v x).mp hv), five] at h
      exact h
    have many := sum_le_sum four
    have scarce := sum_le_sum cap
    rw [exchange N (N x) M sym] at many
    simp only [sum_const, Nat.nsmul_eq_mul, Nat.mul_one, five] at many scarce
    omega
  have mid : M.card ≤ 20 := by
    have sub : M ⊆ (N x).biUnion fun u => (N u).erase x := by
      intro z hz
      obtain ⟨u, p, q⟩ := G.mid x z ((mm _).1 hz)
      have neq : z ≠ x := by
        rintro rfl
        have := (R.eq_zero_iff z z).2 rfl
        rcases (mm _).1 hz with h | h <;> omega
      exact mem_biUnion.mpr ⟨u, (nn _ _).2 p, mem_erase.mpr ⟨neq, (nn _ _).2 q⟩⟩
    calc
      M.card ≤ _ := card_le_card sub
      _ ≤ ∑ u ∈ N x, ((N u).erase x).card := card_biUnion_le
      _ ≤ ∑ _u ∈ N x, 4 := by
        apply sum_le_sum
        intro u hu
        rw [card_erase_of_mem ((sym u x).mp hu)]
        have := deg u
        omega
      _ ≤ 20 := by
        simp only [sum_const, smul_eq_mul]
        have := deg x
        omega
  have fbound : F.card ≤ 12 := by
    by_cases e : F.Nonempty
    · obtain ⟨y, hy⟩ := e
      have := (pack y hy).1
      have := icap y hy
      omega
    · simp [not_nonempty_iff_eq_empty.mp e]
  have parity := not_eleven N F sym (fun u => by simp [nn, (R.eq_zero_iff _ _).2 rfl])
    fun y hy => ⟨(pack y hy).1, icap y hy⟩
  have fupper : F.card ≤ 10 := by
    by_contra! gt
    exact not12 (by omega)
  refine ⟨fupper, by omega, ?_⟩
  intro n
  have f10 : F.card = 10 := by omega
  have m20 : M.card = 20 := by omega
  let g (v : X) : Fin 4 :=
    if R.L x v = 0 then 0 else if R.L x v = 3 then 1 else if R.L x v = 4 then 3 else 2
  let S : Fin 4 → Finset X := ![{x}, N x, M, F]
  have part (j : Fin 4) (v : X) : v ∈ S j ↔ g v = j := by
    have eq : v = x ↔ R.L x v = 0 := eq_comm.trans (R.eq_zero_iff _ _).symm
    rcases G.palette x v with h | h | h | h | h <;> fin_cases j <;> simp [S, g, nn, mm, fm, eq, h]
  have zero (v : X) : g v = 0 ↔ v = x := (part 0 v).symm.trans mem_singleton
  have sizes (j : Fin 4) : (S j).card = size j := by
    fin_cases j
    · exact card_singleton _
    · exact five _
    · exact m20
    · exact f10
  apply equitable N x g S part zero sizes sym five _ short
  intro v
  let r (j : Fin 4) := (N v ∩ S j).card
  change bounds (g v) r
  have is1 : g v = 1 ↔ v ∈ N x := (part 1 v).symm
  have is2 : g v = 2 ↔ v ∈ M := (part 2 v).symm
  have is3 : g v = 3 ↔ v ∈ F := (part 3 v).symm
  have zcount : r 0 = quota (g v) 0 := by
    have eq : r 0 = (if g v = 1 then 1 else 0) := by
      change (N v ∩ {x}).card = _
      by_cases e : g v = 1
      · simp [e, (sym v x).1 (is1.1 e)]
      · have notmem := mt (fun (hh : x ∈ N v) => is1.2 ((sym v x).2 hh)) e
        simp [e, notmem]
    rw [eq]
    generalize g v = i
    fin_cases i <;> decide
  refine ⟨zcount, ?_, ?_, ?_, ?_⟩
  · generalize eq : g v = i
    fin_cases i
    · have vx := (zero v).1 eq
      subst v
      change 5 ≤ (N x ∩ N x).card
      simp [five]
    · exact Nat.zero_le _
    · obtain ⟨w, hw, wv⟩ := G.mid x v ((mm _).1 (is2.1 eq))
      exact card_pos.mpr ⟨w, mem_inter.mpr ⟨(nn _ _).2 ((G.sym _ _).trans wv), (nn _ _).2 hw⟩⟩
    · exact Nat.zero_le _
  · intro h
    change (N v ∩ F).card = 0
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨vy, fy⟩ := mem_inter.mp hy
    have cyc := R.cyc x y v
    rw [(nn _ _).1 vy, (fm _).1 fy] at cyc
    rcases h with zv | nv
    · rw [(zero v).1 zv, (R.eq_zero_iff x x).2 rfl] at cyc
      contradiction
    · rw [(nn _ _).1 (is1.1 nv)] at cyc
      contradiction
  · intro hv
    have col := (mm _).1 (is2.1 hv)
    obtain ⟨y, fv, vy⟩ := R.wit x v 4 3 (by decide) (by decide)
      (by rcases col with h | h <;> rw [h] <;> decide)
    exact ⟨card_pos.mpr ⟨y, mem_inter.mpr ⟨(nn _ _).2 ((G.sym _ _).trans vy), (fm _).2 fv⟩⟩,
      ocap v (fun he => (by decide : (2 : Fin 4) ≠ 3) (hv.symm.trans (is3.2 he)))⟩
  · intro hv
    have h := (pack v (is3.1 hv)).1
    exact ⟨by change 2 ≤ (N v ∩ F).card; omega, icap v (is3.1 hv)⟩

/-- A point has at most ten far points. -/
theorem far_bound (R : C.Rep X) (x : X) : (shell R x 4).card ≤ 10 := by
  classical
  exact (analysis R x).1

/-- A representation has at most 34 points. -/
theorem bound34 (R : C.Rep X) (x : X) : Fintype.card X ≤ 34 := by
  classical
  have maxsize := (analysis R x).2.1
  obtain ⟨k, even⟩ := (degree_parity R).1
  by_contra! lower
  have n : Fintype.card X = 36 := by omega
  apply impossible (fun v => shell R v 3) n _ (fun v => (analysis R v).2.2 n)
  intro v
  simp [(R.eq_zero_iff v v).2 rfl]

end Bounded2997

end Cslib.RelationAlgebra
