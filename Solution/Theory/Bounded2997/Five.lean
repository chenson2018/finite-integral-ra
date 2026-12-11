/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Every point of a representation of $2997_{3013}$ has five `c`-neighbours

In a representation of $2997_{3013}$ (`Solution.Theory.Bounded2997.Basic`) every point has four
or five `c`-neighbours. This file shows that it has five (`degree_five`):

* Some point has five (`some_five`): if every point had four, the twelve points at `a` or `b`
  from a point `x` would each have one `c`-neighbour far from `x`, and counting the paths among
  the far points of `x` gives a contradiction (`four_ball`).
* Two `c`-neighbours have the same number of `c`-neighbours (`no_mixed`): if `x` had four and
  its neighbour `y` five, the four other neighbours of `y` and a point at `d` from `y` and from a
  neighbour of `x` would give five rows of colours to the three other neighbours of `x`, two of
  which agree; the rows are permutations of `a, b, d`, and two equal rows on points joined by
  `a` or `b` give a monochromatic triangle.
* Every point is joined to every other by a path of `c`.

The argument is due to another agent of this project.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded2997

open Bounded Finset

/-- Paths of length at most two among a set `F` of a graph `N` in which points of `F` have at most
two neighbours in `F` and the others at most one: `F` has at most `1 + 2 r` points, where `r` is
the number of neighbours in `F` of any point of `F`. -/
theorem four_ball {X : Type*} [DecidableEq X] (N : X → Finset X) (F : Finset X)
    (sym : ∀ u v, u ∈ N v ↔ v ∈ N u)
    (inside : ∀ u ∈ F, (N u ∩ F).card ≤ 2)
    (outside : ∀ u ∉ F, (N u ∩ F).card ≤ 1)
    (short : ∀ y ∈ F, ∀ z ∈ F, y = z ∨ z ∈ N y ∨ ∃ w ∈ N y, z ∈ N w)
    (y : X) (hy : y ∈ F) : F.card ≤ 1 + 2 * (N y ∩ F).card := by
  let B (u : X) := (N u ∩ F).erase y
  have bound (u) (h : u ∈ N y) : (B u).card ≤ if u ∈ F then 1 else 0 := by
    have mem := mem_inter.mpr ⟨(sym u y).1 h, hy⟩
    simp only [B, card_erase_of_mem mem]
    split
    · have := inside u (by assumption)
      omega
    · have := outside u (by assumption)
      omega
  have sub : F ⊆ {y} ∪ (N y ∩ F) ∪ (N y).biUnion B := by
    intro u hu
    by_cases eq : u = y
    · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr eq))
    rcases short y hy u hu with h | h | ⟨w, p, q⟩
    · exact False.elim (eq h.symm)
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨h, hu⟩))
    · exact mem_union_right _
        (mem_biUnion.mpr ⟨w, p, mem_erase.mpr ⟨eq, mem_inter.mpr ⟨q, hu⟩⟩⟩)
  have h := card_le_card sub
  have h₁ := card_union_le ({y} : Finset X) (N y ∩ F)
  have h₂ := card_union_le ({y} ∪ (N y ∩ F)) ((N y).biUnion B)
  have h₃ : ((N y).biUnion B).card ≤ ∑ u ∈ N y, (B u).card := card_biUnion_le
  have h₄ := sum_le_sum bound
  simp only [card_singleton] at h₁
  have s : (∑ u ∈ N y, if u ∈ F then 1 else 0) = (N y ∩ F).card := by simp
  omega

theorem midC (u : Fin 5) (h : u.val = 1 ∨ u.val = 2) (j : Fin 4) :
    C.cyc (j.val + 1) 3 u = true := by
  revert u h j
  decide +kernel

variable {X : Type} [Fintype X]

/-- Some point has five `c`-neighbours. -/
theorem some_five (R : C.Rep X) (x : X) : ∃ y, (shell R y 3).card = 5 := by
  classical
  let G := graph R laws
  let N (y : X) := shell R y 3
  let M := univ.filter fun z => R.L x z = 1 ∨ R.L x z = 2
  let F := shell R x 4
  have nn (y z) : z ∈ N y ↔ R.L y z = 3 := by simp [N]
  have mm (z) : z ∈ M ↔ R.L x z = 1 ∨ R.L x z = 2 := by simp [M]
  have ff (z) : z ∈ F ↔ R.L x z = 4 := by simp [F]
  have sym (u v) : u ∈ N v ↔ v ∈ N u := by simp only [nn, G.sym v u]
  change ∃ y, (N y).card = 5
  by_contra! none
  have four (v) : (N v).card = 4 := by
    change (shell R v 3).card = 4
    have := star_le R v
    have := le_star R v
    have h : (shell R v 3).card ≠ 5 := none v
    omega
  have one (v) (hv : v ∈ M) (j : Fin 4) :
      ((N v).filter fun z => R.L x z = j.val + 1).card = 1 := by
    have wit (i : Fin 4) := R.wit x v (i.val + 1) 3 (by change i.val + 1 < 5; omega)
      (by decide) (midC ⟨_, R.lt x v⟩ ((mm _).1 hv) i)
    let w (i : Fin 4) := (wit i).choose
    have color (i) : R.L x (w i) = i.val + 1 := (wit i).choose_spec.1
    have near (i) : w i ∈ N v := (nn _ _).2 ((G.sym _ _).trans (wit i).choose_spec.2)
    have inj : Function.Injective w := by
      intro i j e
      apply Fin.ext
      have h := (color i).symm.trans ((congrArg (R.L x) e).trans (color j))
      omega
    have fill : univ.image w = N v := by
      apply eq_of_subset_of_card_le (fun z hz => ?_)
        (by simp [four, card_image_of_injective _ inj])
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact near i
    have eq : (N v).filter (fun z => R.L x z = j.val + 1) = {w j} := by
      ext z
      constructor
      · intro hz
        obtain ⟨hz, lab⟩ := mem_filter.mp hz
        rw [← fill] at hz
        obtain ⟨i, _, rfl⟩ := mem_image.mp hz
        have h := color i
        have ij : i = j := Fin.ext (by omega)
        exact mem_singleton.mpr (congrArg w ij)
      · intro hz
        obtain rfl := mem_singleton.mp hz
        exact mem_filter.mpr ⟨near _, color _⟩
    simp [eq]
  have mNear (v) (hv : v ∈ M) : (N v ∩ N x).card = 1 := by
    have e : N v ∩ N x = (N v).filter (fun z => R.L x z = 3) := by
      ext
      simp [nn]
    rw [e]
    exact one v hv 2
  have mFar (v) (hv : v ∈ M) : (N v ∩ F).card = 1 := by
    have e : N v ∩ F = (N v).filter (fun z => R.L x z = 4) := by
      ext
      simp [ff]
    rw [e]
    exact one v hv 3
  have nMid (v) (hv : v ∈ N x) : (N v ∩ M).card = 3 := by
    have e : N v ∩ M = (N v).erase x := by
      ext z
      constructor
      · intro h
        obtain ⟨q, m⟩ := mem_inter.mp h
        refine mem_erase.mpr ⟨?_, q⟩
        rintro rfl
        have zero := (R.eq_zero_iff z z).2 rfl
        rcases (mm _).1 m with h | h <;> omega
      · intro h
        obtain ⟨ne, q⟩ := mem_erase.mp h
        have two := G.two v x z (Ne.symm ne) ((nn _ _).1 ((sym v x).1 hv)) ((nn _ _).1 q)
        exact mem_inter.mpr ⟨q, (mm _).2 two⟩
    rw [e, card_erase_of_mem ((sym v x).1 hv), four]
  have msize : M.card = 12 := by
    have h := exchange N M (N x) sym
    rw [sum_congr rfl mNear, sum_congr rfl nMid] at h
    simpa [four] using h
  have far_near (u v) (fu : u ∈ F) (uv : v ∈ N u) : v ∈ F ∨ v ∈ M := by
    have cy := R.cyc x u v
    have q := (G.sym _ _).trans ((nn _ _).1 uv)
    rw [q, (ff _).1 fu] at cy
    have z : R.L x v ≠ 0 := by
      intro h
      rw [h] at cy
      contradiction
    have s : R.L x v ≠ 3 := by
      intro h
      rw [h] at cy
      contradiction
    have b : R.L x v < 5 := R.lt x v
    simp only [ff, mm]
    omega
  have split (y) (hy : y ∈ F) : (N y ∩ M).card + (N y ∩ F).card = 4 := by
    have e : (N y ∩ M) ∪ (N y ∩ F) = N y := by
      apply le_antisymm (union_subset inter_subset_left inter_subset_left)
      intro z hz
      rcases far_near y z hy hz with h | h
      · exact mem_union_right _ (mem_inter.mpr ⟨hz, h⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨hz, h⟩)
    have ds : Disjoint (N y ∩ M) (N y ∩ F) := by
      rw [disjoint_left]
      intro z a b
      have := (ff _).1 (mem_inter.mp b).2
      rcases (mm _).1 (mem_inter.mp a).2 with h | h <;> omega
    rw [← card_union_of_disjoint ds, e, four]
  have cap (y) (hy : y ∈ F) : 1 ≤ (N y ∩ F).card ∧ (N y ∩ F).card ≤ 2 := by
    have edge := (ff _).1 hy
    obtain ⟨a, ha, sa⟩ := R.wit x y 1 3 (by decide) (by decide) (by rw [edge]; decide)
    obtain ⟨b, hb, sb⟩ := R.wit x y 2 3 (by decide) (by decide) (by rw [edge]; decide)
    obtain ⟨d, hd, sd⟩ := R.wit x y 4 3 (by decide) (by decide) (by rw [edge]; decide)
    have ne : a ≠ b := by
      rintro rfl
      omega
    have sub : ({a, b} : Finset X) ⊆ N y ∩ M := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨(nn _ _).2 ((G.sym _ _).trans sa), (mm _).2 (.inl ha)⟩
      · exact mem_inter.mpr ⟨(nn _ _).2 ((G.sym _ _).trans sb), (mm _).2 (.inr hb)⟩
    have lb := card_le_card sub
    simp only [mem_singleton, ne, not_false_eq_true, card_insert_of_notMem,
      card_singleton] at lb
    have m := split y hy
    exact ⟨card_pos.mpr ⟨d, mem_inter.mpr ⟨(nn _ _).2 ((G.sym _ _).trans sd), (ff _).2 hd⟩⟩,
      by omega⟩
  have out (v) (hv : v ∉ F) : (N v ∩ F).card ≤ 1 := by
    by_cases h : v ∈ M
    · exact (mFar v h).le
    · have z : N v ∩ F = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨vy, fy⟩ := mem_inter.mp hy
        exact (far_near y v fy ((sym y v).1 vy)).elim hv h
      simp [z]
  have short (y) (hy : y ∈ F) (z) (hz : z ∈ F) :
      y = z ∨ z ∈ N y ∨ ∃ w ∈ N y, z ∈ N w := by
    by_cases eq : y = z
    · exact .inl eq
    have nz := mt (R.eq_zero_iff y z).1 eq
    have nf : R.L y z ≠ 4 := by
      intro h
      have t := R.cyc y z x
      rw [G.sym y x, (ff _).1 hy, (ff _).1 hz, h] at t
      contradiction
    by_cases near : R.L y z = 3
    · exact .inr (.inl ((nn _ _).2 near))
    have b : R.L y z < 5 := R.lt y z
    obtain ⟨w, p, q⟩ := G.mid y z (by change R.L y z = 1 ∨ R.L y z = 2; omega)
    exact .inr (.inr ⟨w, (nn _ _).2 p, (nn _ _).2 q⟩)
  have pack := four_ball N F sym (fun y hy => (cap y hy).2) out short
  have ex := exchange N M F sym
  rw [sum_congr rfl mFar] at ex
  simp only [sum_const, Nat.nsmul_eq_mul, mul_one, msize] at ex
  have lower : 4 ≤ F.card := by
    have bound (y) (hy : y ∈ F) : (N y ∩ M).card ≤ 3 := by
      have := (cap y hy).1
      have := split y hy
      omega
    have h := sum_le_sum bound
    simp only [sum_const, Nat.nsmul_eq_mul] at h
    omega
  have exactTwo (y) (hy : y ∈ F) : (N y ∩ M).card = 2 := by
    have := pack y hy
    have := (cap y hy).2
    have := split y hy
    omega
  rw [sum_congr rfl exactTwo] at ex
  simp only [sum_const, Nat.nsmul_eq_mul] at ex
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < F.card by omega)
  have := pack y hy
  have := (cap y hy).2
  omega

/-- The rows of colours `a, b, d` (in some order) that three points can have towards a fourth. -/
def paint (r : Fin 6) (j : Fin 3) : ℕ :=
  (#[1, 2, 4, 1, 4, 2, 2, 1, 4, 2, 4, 1, 4, 1, 2, 4, 2, 1] : Array ℕ)[3 * r.val + j.val]!

theorem permutes (f : Fin 3 → Fin 5)
    (all : ∀ c : Fin 5, c.val = 1 ∨ c.val = 2 ∨ c.val = 4 → ∃ j, (f j).val = c.val) :
    ∃ r, ∀ j, (f j).val = paint r j := by
  have test : ∀ a b c : Fin 5, (∀ t : Fin 5, t.val = 1 ∨ t.val = 2 ∨ t.val = 4 →
      ∃ j, (![a, b, c] : Fin 3 → Fin 5) j = t) →
      ∃ r, ∀ j, ((![a, b, c] : Fin 3 → Fin 5) j).val = paint r j := by
    decide +kernel
  have eta : ![f 0, f 1, f 2] = f := by
    funext i
    fin_cases i <;> rfl
  have result := test (f 0) (f 1) (f 2) (by
    rw [eta]
    intro t ht
    obtain ⟨j, hj⟩ := all t ht
    exact ⟨j, Fin.ext hj⟩)
  simpa only [eta] using result

theorem only_two (r s t : Fin 6) (i : Fin 3) (h : paint r i = 4)
    (hs : paint s i = 4) (ht : paint t i = 4) : r = s ∨ r = t ∨ s = t := by
  revert r s t i
  decide +kernel

theorem repeats (f : Fin 4 → Fin 3) : ∃ i j, i ≠ j ∧ f i = f j := by
  by_contra! h
  have inj : Function.Injective f := by
    intro i j eq
    by_contra e
    exact h i j e eq
  have := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin] at this
  omega

theorem demands (a c : Fin 5)
    (active : (a.val = 1 ∨ a.val = 2) ∧ c.val ≠ 0 ∨ a.val = 4 ∧ (c.val = 1 ∨ c.val = 2)) :
    C.cyc 3 a c = true := by
  revert a c
  decide +kernel

theorem dd (c : Fin 5) (h : c.val = 1 ∨ c.val = 2) : C.cyc 4 4 c = true := by
  revert c
  decide +kernel

/-- A point with four `c`-neighbours has no `c`-neighbour with five. -/
theorem no_mixed (R : C.Rep X) (x y : X) (near : R.L x y = 3)
    (four : (shell R x 3).card = 4) (five : (shell R y 3).card = 5) : False := by
  classical
  let G := graph R laws
  let N (u : X) := shell R u 3
  have nn (u v) : v ∈ N u ↔ R.L u v = 3 := by simp [N]
  let Z := (N x).erase y
  let U := (N y).erase x
  have zc : Z.card = 3 := by
    rw [card_erase_of_mem ((nn _ _).2 near)]
    change (shell R x 3).card - 1 = 3
    rw [four]
  have uc : U.card = 4 := by
    rw [card_erase_of_mem ((nn _ _).2 ((G.sym _ _).trans near))]
    change (shell R y 3).card - 1 = 4
    rw [five]
  let ez := Z.equivFinOfCardEq zc
  let eu := U.equivFinOfCardEq uc
  let z (i : Fin 3) := (ez.symm i).val
  let u (i : Fin 4) := (eu.symm i).val
  have zmem (i) := mem_erase.mp (ez.symm i).property
  have umem (i) := mem_erase.mp (eu.symm i).property
  have wz (v) (h : v ∈ N x) (d : v ≠ y) : ∃ i, z i = v :=
    ⟨ez ⟨v, mem_erase.mpr ⟨d, h⟩⟩, congrArg Subtype.val (ez.symm_apply_apply _)⟩
  have yu (i) : R.L y (u i) = 3 := (nn _ _).1 (umem i).2
  have xu (i) : R.L x (u i) = 1 ∨ R.L x (u i) = 2 :=
    G.two y x _ (Ne.symm (umem i).1) ((G.sym _ _).trans near) (yu i)
  let colors (w : X) (j : Fin 3) : Fin 5 := ⟨R.L (z j) w, R.lt _ _⟩
  have get (w : X) (a : Fin 5) (cy : C.cyc 3 a (R.L x w) = true) (ne : R.L y w ≠ a.val) :
      ∃ j, (colors w j).val = a.val := by
    obtain ⟨v, hx, hv⟩ := R.wit x w 3 a (by decide) a.isLt cy
    obtain ⟨j, rfl⟩ := wz v ((nn _ _).2 hx) (by rintro rfl; exact ne hv)
    exact ⟨j, hv⟩
  have rows (i) : ∃ r, ∀ j, (colors (u i) j).val = paint r j := by
    apply permutes
    intro c hc
    have h := xu i
    apply get
    · apply demands c ⟨_, R.lt _ _⟩
      rcases hc with a | b | d
      · exact .inl ⟨.inl a, by rcases h with h | h <;> simp [h]⟩
      · exact .inl ⟨.inr b, by rcases h with h | h <;> simp [h]⟩
      · exact .inr ⟨d, h⟩
    · rw [yu]
      rcases hc with e | e | e <;> omega
  let r (i : Fin 4) := (rows i).choose
  have re (i j) : R.L (z j) (u i) = paint (r i) j := (rows i).choose_spec j
  have exists4 : ∀ r : Fin 6, ∃ i, paint r i = 4 := by decide +kernel
  let pos (i : Fin 4) := (exists4 (r i)).choose
  obtain ⟨i, j, ij, eq⟩ := repeats pos
  let k := pos i
  have ik : paint (r i) k = 4 := (exists4 (r i)).choose_spec
  have jk : paint (r j) k = 4 := by
    change paint (r j) (pos i) = 4
    rw [eq]
    exact (exists4 (r j)).choose_spec
  have yz : R.L y (z k) = 1 ∨ R.L y (z k) = 2 :=
    G.two x y _ (Ne.symm (zmem k).1) near ((nn _ _).1 (zmem k).2)
  obtain ⟨t, yt, tz⟩ := R.wit y (z k) 4 4 (by decide) (by decide) (dd ⟨_, R.lt _ _⟩ yz)
  have zt := (G.sym (z k) t).trans tz
  have xt : R.L x t ≠ 0 := by
    intro h
    have e := (R.eq_zero_iff _ _).1 h
    have ny := (G.sym y x).trans near
    rw [e] at ny
    omega
  have trow : ∃ s, ∀ p, (colors t p).val = paint s p := by
    apply permutes
    intro c hc
    rcases hc with a | b | d
    · exact get _ c (demands c ⟨_, R.lt _ _⟩ (.inl ⟨.inl a, xt⟩)) (by rw [yt, a]; decide)
    · exact get _ c (demands c ⟨_, R.lt _ _⟩ (.inl ⟨.inr b, xt⟩)) (by rw [yt, b]; decide)
    · exact ⟨k, zt.trans d.symm⟩
  obtain ⟨s, st⟩ := trow
  have sk : paint s k = 4 := (st k).symm.trans zt
  have not_equal {v w : X} {r s : Fin 6}
      (rv : ∀ p, R.L (z p) v = paint r p) (sw : ∀ p, R.L (z p) w = paint s p)
      (vw : R.L v w = 1 ∨ R.L v w = 2) : r ≠ s := by
    rintro rfl
    have hits : ∀ r : Fin 6, (∃ p, paint r p = 1) ∧ ∃ p, paint r p = 2 := by decide +kernel
    rcases vw with a | b
    · obtain ⟨p, h⟩ := (hits _).1
      exact (G.triangle (z p) v w).1 ⟨(rv p).trans h, a, (sw p).trans h⟩
    · obtain ⟨p, h⟩ := (hits _).2
      exact (G.triangle (z p) v w).2 ⟨(rv p).trans h, b, (sw p).trans h⟩
  have away (l : Fin 4) (far : paint (r l) k = 4) : R.L (u l) t = 1 ∨ R.L (u l) t = 2 := by
    have zu := (re l k).trans far
    have h1 := R.cyc y t (u l)
    rw [yu, yt] at h1
    have h2 := R.cyc (z k) t (u l)
    rw [zu, zt] at h2
    have check : ∀ c : Fin 5, C.cyc 3 c 4 = true → C.cyc 4 c 4 = true → c.val = 1 ∨ c.val = 2 := by
      decide +kernel
    exact check ⟨_, R.lt _ _⟩ h1 h2
  have diff : u i ≠ u j := fun e => ij (eu.symm.injective (Subtype.ext e))
  have d₁ := not_equal (re i) (re j) (G.two y _ _ diff (yu i) (yu j))
  have d₂ := not_equal (re i) st (away i ik)
  have d₃ := not_equal (re j) st (away j jk)
  exact (only_two _ _ _ _ ik jk sk).elim d₁ (fun h => h.elim d₂ d₃)

/-- Every point of a representation has five `c`-neighbours. -/
theorem degree_five (R : C.Rep X) (x : X) : (shell R x 3).card = 5 := by
  let G := graph R laws
  obtain ⟨f, hf⟩ := some_five R x
  have same (u v) (uv : R.L u v = 3) (hu : (shell R u 3).card = 5) :
      (shell R v 3).card = 5 := by
    have := star_le R v
    have := le_star R v
    by_contra ne
    exact no_mixed R v u ((G.sym _ _).trans uv) (by omega) hu
  have mid (u v) (uv : R.L u v = 1 ∨ R.L u v = 2) (hu : (shell R u 3).card = 5) :
      (shell R v 3).card = 5 := by
    obtain ⟨w, a, b⟩ := G.mid u v uv
    exact same w v b (same u w a hu)
  rcases G.palette f x with z | z | z | z | z
  · rw [(R.eq_zero_iff _ _).1 z] at hf
    exact hf
  · exact same f x z hf
  · exact mid f x (.inl z) hf
  · exact mid f x (.inr z) hf
  · obtain ⟨w, a, b⟩ := G.far f x z 1 (.inl rfl)
    exact mid w x (.inl b) (same f w a hf)

end Bounded2997

end Cslib.RelationAlgebra
