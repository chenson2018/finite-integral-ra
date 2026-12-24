/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.RA1042.Diagram
import Mathlib.Basic.Finite.Sum

namespace RACatalog.S2N1.RA1042

namespace Diagram

variable {V : Type} {D : Diagram} {C : Chart V}

private abbrev Points (D : Diagram) (V : Type) :=
  V ⊕ {i : Fin D.n // 5 ≤ i.val}

private structure Assignment (D : Diagram) (C : Chart V) where
  valid : D.Valid
  good : C.Good
  relabel : Block → Block
  inj : Function.Injective relabel
  index : V → ℕ
  bound : ∀ x, index x < 5
  covers : ∀ i < 5, ∃ x, index x = i
  block : ∀ x, relabel (D.cls (index x)) = C.cls x
  may : ∀ ⦃x y⦄, C.arr x y → D.May (index x) (index y)

namespace Assignment

variable (P : Assignment D C)

private def tag : Points D V → ℕ
  | .inl x => P.index x
  | .inr i => i.val.val

private def edge (x y : Points D V) : Prop :=
  match x, y with
  | .inl a, .inl b => C.arr a b
  | _, _ => D.arr (P.tag x) (P.tag y)

private theorem tag_lt (x : Points D V) : P.tag x < D.n := by
  cases x with
  | inl a => exact (P.bound a).trans_le (P.valid.size.1.trans P.valid.size.2.le)
  | inr i => exact i.val.isLt

private theorem tag_onto {i : ℕ} (hi : i < D.n) : ∃ x, P.tag x = i := by
  by_cases h : i < 5
  · obtain ⟨x, hx⟩ := P.covers i h
    exact ⟨.inl x, hx⟩
  exact ⟨.inr ⟨⟨i, hi⟩, Nat.le_of_not_lt h⟩, rfl⟩

private theorem old_or_new (x : Points D V) : (∃ a, x = .inl a) ∨ 5 ≤ P.tag x := by
  cases x with
  | inl a => exact .inl ⟨a, rfl⟩
  | inr i => exact .inr i.property

private theorem edge_of_arr {x y} (h : D.arr (P.tag x) (P.tag y)) : P.edge x y := by
  cases x <;> cases y
  · exact (P.valid.empty _ (P.bound _) _ (P.bound _) h).elim
  all_goals exact h

private theorem edge_may {x y} (h : P.edge x y) : D.May (P.tag x) (P.tag y) := by
  cases x <;> cases y
  · exact P.may h
  all_goals exact .inl h

private theorem acyc {x y z} (hx : 5 ≤ P.tag x) (a : P.edge x y) (b : P.edge y z)
    (c : P.edge z x) : False :=
  P.valid.acyc _ (P.tag_lt x) _ (P.tag_lt y) _ (P.tag_lt z) hx
    (P.edge_may a) (P.edge_may b) (P.edge_may c)

private def chart : Chart (Points D V) where
  cls x := P.relabel (D.cls (P.tag x))
  arr := P.edge
  sep := by
    intro x y h e
    have k := P.inj e
    rcases P.edge_may h with a | ⟨_, _, ne, _⟩
    · exact P.valid.sep _ (P.tag_lt x) _ (P.tag_lt y) a k
    · exact ne k
  asymm := by
    intro x y h k
    have t := P.valid.asymm _ (P.tag_lt x) _ (P.tag_lt y)
    cases x <;> cases y
    · exact C.asymm h k
    all_goals exact t h k
  acyc := by
    intro x y z a b c
    rcases P.old_or_new x with ⟨u, rfl⟩ | hx
    · rcases P.old_or_new y with ⟨v, rfl⟩ | hy
      · rcases P.old_or_new z with ⟨w, rfl⟩ | hz
        · exact C.acyc a b c
        · exact P.acyc hz c a b
      · exact P.acyc hy b c a
    · exact P.acyc hx a b c
  fork := by
    intro x y z a b h
    have ne : D.cls (P.tag y) ≠ D.cls (P.tag z) := fun e => h (congrArg P.relabel e)
    have fresh : 5 ≤ P.tag y ∨ 5 ≤ P.tag z ∨ 5 ≤ P.tag x → P.edge y z ∨ P.edge z y :=
      fun h' => (P.valid.fork _ (P.tag_lt y) _ (P.tag_lt z) _ (P.tag_lt x) h'
        (P.edge_may a) (P.edge_may b) ne).imp P.edge_of_arr P.edge_of_arr
    rcases P.old_or_new y with ⟨v, rfl⟩ | hy
    · rcases P.old_or_new z with ⟨w, rfl⟩ | hz
      · rcases P.old_or_new x with ⟨u, rfl⟩ | hx
        · exact C.fork a b fun e => h ((P.block v).trans (e.trans (P.block w).symm))
        · exact fresh (.inr (.inr hx))
      · exact fresh (.inr (.inl hz))
    · exact fresh (.inl hy)

private theorem embeds : C.Embeds P.chart Sum.inl :=
  ⟨Sum.inl_injective, P.block, fun _ _ => Iff.rfl⟩

private theorem pred {x : Points D V} {Q : ℕ → Prop} (hx : P.tag x < 5)
    (hp : D.Pred (P.tag x) Q) : ∃ z, P.edge z x ∧ Q (P.tag z) := by
  rcases P.old_or_new x with ⟨a, rfl⟩ | h
  · obtain ⟨c, ne, hQ⟩ := hp
    obtain ⟨b, e, hb⟩ := P.good.incoming a (P.relabel c)
      (fun he => ne (P.inj ((P.block a).trans he)))
    exact ⟨.inl b, hb, hQ _ (P.bound b) (P.inj ((P.block b).trans e))⟩
  · exact (Nat.not_lt_of_le h hx).elim

private theorem cp {x y : Points D V} (h : D.arr (P.tag x) (P.tag y)) :
    ∃ z, P.edge z x ∧ P.edge z y := by
  rcases P.valid.cp _ (P.tag_lt x) _ (P.tag_lt y) h with
    ⟨i, hi, a, b⟩ | ⟨hx, hp⟩ | ⟨hy, hp⟩
  · obtain ⟨z, rfl⟩ := P.tag_onto hi
    exact ⟨z, P.edge_of_arr a, P.edge_of_arr b⟩
  · obtain ⟨z, a, b⟩ := P.pred hx hp
    exact ⟨z, a, P.edge_of_arr b⟩
  · obtain ⟨z, a, b⟩ := P.pred hy hp
    exact ⟨z, P.edge_of_arr b, a⟩

private theorem path {x y : Points D V} (h : 5 ≤ P.tag x ∨ 5 ≤ P.tag y)
    (ne : x ≠ y) (he : P.chart.cls x = P.chart.cls y) :
    ∃ z, P.edge x z ∧ P.edge z y := by
  have diff : P.tag x ≠ P.tag y := by
    intro e
    have hx : 5 ≤ P.tag x := h.elim id (fun a => e.symm ▸ a)
    have hy : 5 ≤ P.tag y := e ▸ hx
    cases x with
    | inl a => exact (Nat.not_lt_of_le hx (P.bound a)).elim
    | inr i =>
      cases y with
      | inl b => exact (Nat.not_lt_of_le hy (P.bound b)).elim
      | inr j => exact ne (congrArg Sum.inr (Subtype.ext (Fin.ext e)))
  rcases P.valid.path _ (P.tag_lt x) _ (P.tag_lt y) h diff (P.inj he) with
    ⟨i, hi, a, b⟩ | ⟨hx, hp⟩ | ⟨hy, hp⟩
  · obtain ⟨z, rfl⟩ := P.tag_onto hi
    exact ⟨z, P.edge_of_arr a, P.edge_of_arr b⟩
  · rcases P.old_or_new x with ⟨a, rfl⟩ | hk
    · obtain ⟨b, hb⟩ := P.good.outgoing a
      refine ⟨.inl b, hb, P.edge_of_arr (hp _ (P.bound b) ?_)⟩
      intro h'
      exact C.sep hb ((P.block a).symm.trans ((congrArg P.relabel h'.symm).trans (P.block b)))
    · exact (Nat.not_lt_of_le hk hx).elim
  · obtain ⟨z, a, b⟩ := P.pred hy hp
    exact ⟨z, P.edge_of_arr b, a⟩

private theorem chart_good : P.chart.Good where
  cp := by
    rintro (a | i) (b | j) h
    · obtain ⟨z, x, y⟩ := P.good.cp h
      exact ⟨.inl z, x, y⟩
    · exact P.cp (x := .inl a) (y := .inr j) h
    · exact P.cp (x := .inr i) (y := .inl b) h
    · exact P.cp (x := .inr i) (y := .inr j) h
  s := by
    intro x y ne e
    rcases P.old_or_new x with ⟨a, rfl⟩ | hx
    · rcases P.old_or_new y with ⟨b, rfl⟩ | hy
      · obtain ⟨z, l, r⟩ := P.good.s (fun he => ne (congrArg Sum.inl he))
          ((P.block a).symm.trans (e.trans (P.block b)))
        exact ⟨.inl z, l, r⟩
      · exact P.path (.inr hy) ne e
    · exact P.path (.inl hx) ne e
  incoming := by
    intro x c ne
    rcases P.old_or_new x with ⟨a, rfl⟩ | hx
    · obtain ⟨b, e, h⟩ := P.good.incoming a c (fun h => ne ((P.block a).trans h))
      exact ⟨.inl b, (P.block b).trans e, h⟩
    · obtain ⟨d, rfl⟩ := Finite.surjective_of_injective P.inj c
      obtain ⟨i, hi, e, h⟩ := P.valid.incoming _ (P.tag_lt x) hx d
        (fun he => ne (congrArg P.relabel he))
      obtain ⟨y, rfl⟩ := P.tag_onto hi
      exact ⟨y, congrArg P.relabel e, P.edge_of_arr h⟩
  outgoing := by
    intro x
    rcases P.old_or_new x with ⟨a, rfl⟩ | hx
    · obtain ⟨b, h⟩ := P.good.outgoing a
      exact ⟨.inl b, h⟩
    · obtain ⟨i, hi, h⟩ := P.valid.outgoing _ (P.tag_lt x) hx
      obtain ⟨y, rfl⟩ := P.tag_onto hi
      exact ⟨y, P.edge_of_arr h⟩

end Assignment

end Diagram

private theorem three_blocks (i : Block) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i
  decide

private def relabel (X Y Z : Block) (i : Block) : Block :=
  if i = 0 then X else if i = 1 then Y else Z

private theorem relabel_inj {X Y Z : Block} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    Function.Injective (relabel X Y Z) := by
  intro i j e
  rcases three_blocks i with rfl | rfl | rfl <;>
    rcases three_blocks j with rfl | rfl | rfl <;>
    first | rfl | simp_all [relabel, Ne.symm hXY, Ne.symm hXZ, Ne.symm hYZ]

private theorem cover {X Y Z : Block} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    {i : Block} (hi : i ≠ X) (hj : i ≠ Y) : i = Z := by
  obtain ⟨a, rfl⟩ := Finite.surjective_of_injective (relabel_inj hXY hXZ hYZ) i
  rcases three_blocks a with rfl | rfl | rfl
  · exact (hi rfl).elim
  · exact (hj rfl).elim
  · rfl

public theorem mixed_of_valid (D : Diagram) (h : D.Valid) : MixedNonempty := by
  classical
  intro V hV C hC x Y Z hXY hXZ hYZ T hT hT' hne
  let f := relabel (C.cls x) Y Z
  have hf : Function.Injective f := relabel_inj hXY hXZ hYZ
  let r := fun y => if y = x then 0 else if C.cls y = C.cls x then 1 else
    if C.cls y = Y then if T y then 2 else 3 else 4
  have hr (y : V) : r y < 5 := by
    unfold r
    split_ifs <;> decide
  have hr₀ (y : V) : r y = 0 ↔ y = x := by
    unfold r
    split_ifs <;> simp_all
  have hr₂ (y : V) : r y = 2 ↔ T y := by
    have t := hT y
    unfold r
    split_ifs <;> grind
  have hr₃ (y : V) (hy : r y = 3) : C.cls y = Y ∧ ¬ T y := by
    unfold r at hy
    split_ifs at hy <;> grind
  have block (y : V) : f (D.cls (r y)) = C.cls y := by
    rw [h.old _ (hr y)]
    by_cases e : y = x
    · subst y
      simp [r, f, relabel]
    by_cases h : C.cls y = C.cls x
    · simp [r, f, relabel, e, h]
    by_cases k : C.cls y = Y
    · by_cases a : T y <;> simp [r, f, relabel, e, k, Ne.symm hXY, a]
    simp [r, f, relabel, e, h, k, (cover hXY hXZ hYZ h k).symm]
  have all : ∀ i < 5, ∃ y, r y = i := by
    obtain ⟨a, ha, ha'⟩ := hC.incoming x Y hXY
    obtain ⟨b, hb, hb'⟩ := hC.incoming a (C.cls x)
      (fun e => hXY (e.symm.trans ha))
    have hbx : b ≠ x := by
      intro he
      subst b
      exact C.asymm ha' hb'
    have hax : a ≠ x := fun e => hXY ((congrArg C.cls e).symm.trans ha)
    have hna : ¬T a := fun t => (hT a t).2 ha'
    obtain ⟨c, hc, -⟩ := hC.incoming x Z hXZ
    have hcx : c ≠ x := fun e => hXZ ((congrArg C.cls e).symm.trans hc)
    obtain ⟨d, hd⟩ := hne
    intro i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨x, (hr₀ x).mpr rfl⟩
    · exact ⟨b, by simp [r, hbx, hb]⟩
    · exact ⟨d, (hr₂ d).mpr hd⟩
    · exact ⟨a, by simp [r, hax, ha, Ne.symm hXY, hna]⟩
    · exact ⟨c, by simp [r, hcx, hc, Ne.symm hXZ, Ne.symm hYZ]⟩
  have may : ∀ ⦃a b⦄, C.arr a b → D.May (r a) (r b) := by
    intro a b hab
    refine .inr ⟨hr a, hr b, ?_, ?_, ?_⟩
    · intro e
      exact C.sep hab ((block a).symm.trans ((congrArg f e).trans (block b)))
    · rintro ⟨ha, hb⟩
      exact (hT a ((hr₂ a).mp ha)).2 ((hr₀ b).mp hb ▸ hab)
    · rintro ⟨ha, hb⟩
      exact (hr₃ b hb).2 (hT' b (hr₃ b hb).1 ((hr₀ a).mp ha ▸ hab))
  let P : Diagram.Assignment D C := ⟨h, hC, f, hf, r, hr, all, block, may⟩
  let w : Diagram.Points D V := .inr ⟨⟨D.w, h.size.2⟩, h.size.1⟩
  refine ⟨Diagram.Points D V, inferInstance, P.chart, Sum.inl, P.embeds, P.chart_good, w,
    ?_, ?_, ?_, ?_⟩
  · change f (D.cls D.w) = Z
    rw [h.goal.1]
    rfl
  · exact (h.goal.2 _ (hr x)).1.mpr ((hr₀ x).mpr rfl)
  · exact fun v a => (hr₀ v).mp ((h.goal.2 _ (hr v)).1.mp a)
  · exact fun v => (h.goal.2 _ (hr v)).2.trans (hr₂ v)

end RACatalog.S2N1.RA1042
