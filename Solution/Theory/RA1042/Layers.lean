/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.RA1042.MixedSpec
public import Solution.Theory.RA1042.Limit
public import Mathlib.Basic.Finite.Sum

@[expose] public section

namespace RACatalog.S2N1.RA1042

namespace Layers

variable {V W : Type}

private theorem third : ∀ i j : Block, ∃ k, i ≠ k ∧ j ≠ k := by decide

private def join (C : Chart V) (D : Chart W) (s : Block) :
    Chart (V ⊕ W) where
  cls := Sum.elim C.cls D.cls
  arr
    | .inl x, .inl y => C.arr x y
    | .inr i, .inr j => D.arr i j
    | .inl x, .inr j => C.cls x ≠ s ∧ D.cls j = s
    | .inr i, .inl y => D.cls i ≠ s ∧ C.cls y = s
  sep := by
    rintro (x|i) (y|j) h
    · exact C.sep h
    · exact fun e => h.1 (e.trans h.2)
    · exact fun e => h.1 (e.trans h.2)
    · exact D.sep h
  asymm := by
    rintro (x|i) (y|j) h k
    · exact C.asymm h k
    · exact k.1 h.2
    · exact h.1 k.2
    · exact D.asymm h k
  acyc := by
    rintro (x|i) (y|j) (z|k) h l m
    · exact C.acyc h l m
    · exact m.1 l.2
    · exact l.1 h.2
    · exact h.1 m.2
    · exact h.1 m.2
    · exact l.1 h.2
    · exact m.1 l.2
    · exact D.acyc h l m
  fork := by
    rintro (x|i) (y|j) (z|k) h l ne
    · exact C.fork h l ne
    · exact Or.inl ⟨fun a => ne (a.trans l.2.symm), l.2⟩
    · exact Or.inr ⟨fun a => ne (h.2.trans a.symm), h.2⟩
    · exact (ne (h.2.trans l.2.symm)).elim
    · exact (ne (h.2.trans l.2.symm)).elim
    · exact Or.inr ⟨fun a => ne (h.2.trans a.symm), h.2⟩
    · exact Or.inl ⟨fun a => ne (a.trans l.2.symm), l.2⟩
    · exact D.fork h l ne

private theorem join_good {C : Chart V} {D : Chart W} (hc : C.Good)
    (hd : D.Good) (s : Block) : (join C D s).Good where
  cp := by
    rintro (x|i) (y|j) h
    · obtain ⟨z, a, b⟩ := hc.cp h
      exact ⟨.inl z, a, b⟩
    · obtain ⟨k, u, t⟩ := third (C.cls x) s
      obtain ⟨z, e, a⟩ := hc.incoming x k u
      exact ⟨.inl z, a, e ▸ Ne.symm t, h.2⟩
    · obtain ⟨k, u, t⟩ := third (D.cls i) s
      obtain ⟨z, e, a⟩ := hd.incoming i k u
      exact ⟨.inr z, a, e ▸ Ne.symm t, h.2⟩
    · obtain ⟨k, a, b⟩ := hd.cp h
      exact ⟨.inr k, a, b⟩
  s := by
    rintro (x|i) (y|j) ne eq
    · obtain ⟨z, a, b⟩ := hc.s (fun e => ne (congrArg Sum.inl e)) eq
      exact ⟨.inl z, a, b⟩
    · change C.cls x = D.cls j at eq
      by_cases t : D.cls j = s
      · obtain ⟨z, a⟩ := hc.outgoing x
        exact ⟨.inl z, a, fun e => C.sep a (eq.trans (t.trans e.symm)), t⟩
      · obtain ⟨k, e, a⟩ := hd.incoming j s t
        exact ⟨.inr k, ⟨fun u => t (eq.symm.trans u), e⟩, a⟩
    · change D.cls i = C.cls y at eq
      by_cases t : D.cls i = s
      · obtain ⟨j, a⟩ := hd.outgoing i
        exact ⟨.inr j, a, fun e => D.sep a (t.trans e.symm), eq.symm.trans t⟩
      · obtain ⟨z, e, a⟩ := hc.incoming y s (fun b => t (eq.trans b))
        exact ⟨.inl z, ⟨t, e⟩, a⟩
    · obtain ⟨k, a, b⟩ := hd.s (fun e => ne (congrArg Sum.inr e)) eq
      exact ⟨.inr k, a, b⟩
  incoming := by
    rintro (x|i) j ne
    · obtain ⟨y, e, a⟩ := hc.incoming x j ne
      exact ⟨.inl y, e, a⟩
    · obtain ⟨k, e, a⟩ := hd.incoming i j ne
      exact ⟨.inr k, e, a⟩
  outgoing := by
    rintro (x|i)
    · obtain ⟨y, a⟩ := hc.outgoing x
      exact ⟨.inl y, a⟩
    · obtain ⟨j, a⟩ := hd.outgoing i
      exact ⟨.inr j, a⟩

private abbrev Slot := Fin 15

private def block (i : Slot) : Block := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

private def arrow (i j : Slot) : Bool := [1, 2, 4, 8].contains ((j.val + 15 - i.val) % 15)

private def circle : Chart Slot where
  cls := block
  arr i j := arrow i j
  sep := by decide +kernel
  asymm := by decide +kernel
  acyc := by decide +kernel
  fork := by decide +kernel

private theorem circle_good : circle.Good where
  cp := by
    change ∀ i j : Slot, arrow i j → ∃ k, arrow k i ∧ arrow k j
    decide +kernel
  s := by
    change ∀ i j : Slot, i ≠ j → block i = block j → ∃ k, arrow i k ∧ arrow k j
    decide +kernel
  incoming := by
    change ∀ (i : Slot) (j : Block), block i ≠ j → ∃ k, block k = j ∧ arrow k i
    decide +kernel
  outgoing := by
    change ∀ i : Slot, ∃ k, arrow i k
    decide +kernel

private theorem slot_exists : ∀ s : Block, ∃ j, block j = s := by decide

private def append (C : Chart V) (s : Block) : Chart (V ⊕ Slot) :=
  join C circle s

private theorem append_good {C : Chart V} (hc : C.Good) (s : Block) :
    (append C s).Good :=
  join_good hc circle_good s

private theorem append_embeds (C : Chart V) (s : Block) :
    C.Embeds (append C s) Sum.inl :=
  ⟨Sum.inl_injective, fun _ => rfl, fun _ _ => Iff.rfl⟩

private def across (s i k : Block) : ℕ :=
  if i = k then 2 else if i = s then 4 else if k = s then 3 else 1

private theorem label_across (C : Chart V) (s : Block) (x : V) (i : Slot) :
    (append C s).label (.inl x) (.inr i) = across s (C.cls x) (block i) := by
  classical
  unfold Chart.label
  simp only [Sum.inl_ne_inr, ↓reduceIte]
  unfold across
  split_ifs <;> simp_all [append, join, circle]

private theorem neutral_label {C : Chart V} {x y : V} (h : C.Neutral x y) :
    C.label x y = 1 := by
  have ne : x ≠ y := fun e => h.1 (congrArg C.cls e)
  simp [Chart.label, ne, h.1, h.2.1, h.2.2]

private theorem arr_label {C : Chart V} {x y : V} (h : C.arr x y) :
    C.label x y = 3 := by
  have ne : x ≠ y := fun e => C.sep h (congrArg C.cls e)
  simp [Chart.label, ne, C.sep h, h]

private theorem rev_label {C : Chart V} {x y : V} (h : C.arr x y) :
    C.label y x = 4 := by
  rw [C.label_conv, arr_label h]
  rfl

private def Pay (C : Chart V) (x y : V) (a b : ℕ) :=
  C.Extend fun D f => ∃ z, D.label (f x) z = a ∧ D.label (f y) z = b

variable {C : Chart V} {x y : V} {a b : ℕ}

private theorem Pay.swap (h : Pay C x y a b) : Pay C y x b a := by
  obtain ⟨W, hw, D, f, he, hg, z, p, q⟩ := h
  exact ⟨W, hw, D, f, he, hg, z, q, p⟩

variable [Finite V]

private theorem pay_here (hc : C.Good) (z : V) (ha : C.label x z = a)
    (hb : C.label y z = b) : Pay C x y a b :=
  ⟨V, inferInstance, C, id, Chart.Embeds.refl C, hc, z, ha, hb⟩

private theorem pay_later (hc : C.Good) (s k : Block)
    (ha : across s (C.cls x) k = a) (hb : across s (C.cls y) k = b) :
    Pay C x y a b := by
  obtain ⟨j, rfl⟩ := slot_exists k
  exact ⟨V ⊕ Slot, inferInstance, append C s, Sum.inl, append_embeds C s,
    append_good hc s, .inr j, (label_across C s x j).trans ha, (label_across C s y j).trans hb⟩

private theorem pay_mixed (mixed : Mixed) (hc : C.Good) (ne : x ≠ y)
    (h : ¬C.arr x y) : Pay C x y 3 1 := by
  obtain ⟨Z, xz, yz⟩ := third (C.cls x) (C.cls y)
  obtain ⟨Y, xy, zy⟩ := third (C.cls x) Z
  obtain ⟨W, hw, D, f, he, hg, w, cw, p, q, t⟩ :=
    mixed C hc x Y Z xy xz zy.symm (fun v => C.cls v = Y ∧ C.arr x v)
      (fun _ a => ⟨a.1, C.asymm a.2⟩) (fun _ a b => ⟨a, b⟩)
  exact ⟨W, hw, D, f, he, hg, w, arr_label p, neutral_label
    ⟨by rw [he.cls, cw]; exact yz, fun r => ne (q y r).symm, fun r => h ((t y).mp r).2⟩⟩

private theorem pay_path (mixed : Mixed) (hc : C.Good) (ne : x ≠ y)
    (h : ¬C.arr y x) : Pay C x y 3 4 := by
  by_cases xy : C.cls x = C.cls y
  · obtain ⟨z, p, q⟩ := hc.s ne xy
    exact pay_here hc z (arr_label p) (rev_label q)
  obtain ⟨Z, xz, yz⟩ := third (C.cls x) (C.cls y)
  obtain ⟨W, hw, D, f, he, hg, w, _, p, _, t⟩ :=
    mixed C hc x (C.cls y) Z xy xz yz (fun v => C.cls v = C.cls y ∧ ¬C.arr v x)
      (fun _ a => a) (fun _ a b => ⟨a, C.asymm b⟩)
  exact ⟨W, hw, D, f, he, hg, w, arr_label p, rev_label ((t y).mpr ⟨rfl, h⟩)⟩

private theorem pay_aux (mixed : Mixed) (hc : C.Good) (ne : x ≠ y) :
    Pay C x y 1 (if C.cls x = C.cls y then 4 else 1) := by
  obtain ⟨s, xs, ys⟩ := third (C.cls x) (C.cls y)
  obtain ⟨X, yX, sX⟩ := third (C.cls y) s
  obtain ⟨i, ci⟩ := slot_exists X
  let A := append C s
  let u : V ⊕ Slot := .inr i
  have ux : A.cls u = X := ci
  have yn : ¬A.arr (.inl y) u := fun h => sX (h.2.symm.trans ci)
  obtain ⟨W, hw, D, f, he, hg, w, cw, _, q, t⟩ :=
    mixed A (append_good hc s) u (C.cls y) s
      (by rw [ux]; exact yX.symm) (by rw [ux]; exact sX.symm) ys
      (fun v => A.cls v = C.cls y ∧ ((v = .inl y ∧ C.cls x = C.cls y) ∨ A.arr u v))
      (fun v a => ⟨a.1, a.2.elim (fun e => e.1.symm ▸ yn) A.asymm⟩)
      (fun _ a b => ⟨a, Or.inr b⟩)
  refine ⟨W, hw, D, f ∘ Sum.inl, (append_embeds C s).trans he, hg, w,
    neutral_label ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Function.comp_apply, he.cls, cw]; exact xs
  · exact fun a => Sum.inl_ne_inr (q _ a)
  · intro r
    rcases ((t _).mp r).2 with e | a
    · exact ne (Sum.inl.inj e.1)
    · exact xs a.2
  · split
    next h => exact rev_label ((t _).mpr ⟨rfl, Or.inl ⟨rfl, h⟩⟩)
    next h =>
      refine neutral_label ⟨?_, fun a => Sum.inl_ne_inr (q _ a), ?_⟩
      · rw [Function.comp_apply, he.cls, cw]; exact ys
      · exact fun r => ((t _).mp r).2.elim (fun e => h e.2) (fun a => ys a.2)

set_option synthInstance.maxSize 4096 in
private theorem classify : ∀ (i j : Block) (c a b : Fin 5),
    ((c.val = 0 ∨ c.val = 2) ↔ i = j) → code.cyc a b c = true →
    let d := code.conv b
    (∃ s k, across s i k = a.val ∧ across s j k = d) ∨
    (a.val = 0 ∧ d = code.conv c) ∨ (a.val = c.val ∧ d = 0) ∨
    (c.val ≠ 0 ∧ (
      (a.val = 4 ∧ d = 4 ∧ (c.val = 3 ∨ c.val = 4)) ∨
      (a.val = 3 ∧ d = 1 ∧ c.val ≠ 3) ∨ (a.val = 1 ∧ d = 3 ∧ c.val ≠ 4) ∨
      (a.val = 3 ∧ d = 4 ∧ c.val ≠ 4) ∨ (a.val = 4 ∧ d = 3 ∧ c.val ≠ 3) ∨
      (a.val = 1 ∧ d = (if i = j then 4 else 1)) ∨
      (a.val = (if j = i then 4 else 1) ∧ d = 1))) := by
  decide +kernel

private theorem all_pairs (mixed : Mixed) (hc : C.Good) (x y : V) (a b : Fin code.k)
    (cy : code.cyc a b (C.label x y) = true) : Pay C x y a (code.conv b) := by
  have eq : (C.label x y = 0 ∨ C.label x y = 2) ↔ C.cls x = C.cls y := by
    unfold Chart.label
    split_ifs <;> simp_all
  have h := classify (C.cls x) (C.cls y) ⟨_, C.label_lt x y⟩ a b eq cy
  rcases h with ⟨s, k, p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨n, h⟩
  · exact pay_later hc s k p q
  · exact pay_here hc x ((C.label_eq_zero_iff x x).mpr rfl |>.trans p.symm)
      ((C.label_conv x y).trans q.symm)
  · exact pay_here hc y p.symm ((C.label_eq_zero_iff y y).mpr rfl |>.trans q.symm)
  have ne : x ≠ y := mt (C.label_eq_zero_iff x y).mpr n
  rcases h with ⟨p, q, t⟩ | ⟨p, q, t⟩ | ⟨p, q, t⟩ | ⟨p, q, t⟩ | ⟨p, q, t⟩ |
      ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p, q]
  · have r : C.arr x y ∨ C.arr y x := by
      change C.label x y = 3 ∨ C.label x y = 4 at t
      unfold Chart.label at t
      split_ifs at t <;> simp_all
    rcases r with r | r
    · obtain ⟨z, u, v⟩ := hc.cp r
      exact pay_here hc z (rev_label u) (rev_label v)
    · obtain ⟨z, u, v⟩ := hc.cp r
      exact pay_here hc z (rev_label v) (rev_label u)
  · exact pay_mixed mixed hc ne (mt arr_label t)
  · exact (pay_mixed mixed hc ne.symm (mt rev_label t)).swap
  · exact pay_path mixed hc ne (mt rev_label t)
  · exact (pay_path mixed hc ne.symm (mt arr_label t)).swap
  · exact pay_aux mixed hc ne
  · exact (pay_aux mixed hc ne.symm).swap

end Layers

/-- TODO -/
theorem mixed_of_nonempty (h : MixedNonempty) : Mixed := by
  intro V _ C hc x Y Z xy xz yz T hi lo
  let A := Layers.append C Y
  let P : V ⊕ Layers.Slot → Prop := Sum.elim T (fun i => Layers.block i = Y)
  have bound : ∀ v, P v → A.cls v = Y ∧ ¬ A.arr v (.inl x) := by
    rintro (v|i) t
    · exact hi v t
    · exact ⟨t, fun r => r.1 t⟩
  have incl : ∀ v, A.cls v = Y → A.arr (.inl x) v → P v := by
    rintro (v|i) t r
    · exact lo v t r
    · exact t
  obtain ⟨i, t⟩ := Layers.slot_exists Y
  obtain ⟨W, hw, D, f, he, hg, w, c, a, p, q⟩ :=
    h A (Layers.append_good hc Y) (.inl x) Y Z xy xz yz P bound incl ⟨.inr i, t⟩
  exact ⟨W, hw, D, f ∘ Sum.inl, (Layers.append_embeds C Y).trans he, hg, w, c, a,
    fun v r => Sum.inl.inj (p _ r), fun v => q (.inl v)⟩

/-- TODO -/
theorem canExtend (mixed : Mixed) : CanExtend := by
  intro V _ C hc x y a b cy
  obtain ⟨W, hw, D, f, he, hg, z, p, q⟩ := Layers.all_pairs mixed hc x y a b cy
  refine ⟨W, hw, D, f, he, hg, z, p, ?_⟩
  rw [D.label_conv, q, sound.lawful.conv_conv b.isLt]

/-- TODO -/
theorem start : ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (C : Chart V), C.Good :=
  ⟨Fin 15, inferInstance, inferInstance, Layers.circle, Layers.circle_good⟩

end RACatalog.S2N1.RA1042
