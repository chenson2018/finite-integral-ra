/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Patches

/-!
# A binary tree representation for $365_{1316}$

Each ordered pair of distinct leaves has a bit. Both bits set gives `a`, neither
gives `b`, and a single bit gives an arrow in the indicated direction.

At a split, each leaf sends the same bit to the entire opposite subtree.
Each subtree also has a coloring. Leaves of one color on the same side
must send the same bit across the split, and those on opposite sides
must send opposite bits. In either child all leaves sending a set bit
acquire color zero, and the remaining colors are shifted up by one.
Consequently the leaves on one side sending a set bit across the split
have arrows between them. This is what ensures consistency of triangles.

We build larger trees by inserting a leaf at a suitable split, retaining
the old bits. The colors at the root are distinct. Below the root, the
color of an inserted leaf records the constraints from the splits above it.
-/

@[expose] public section

namespace Cslib.RelationAlgebra.RA365

abbrev Bits := ℕ → ℕ → Bool
abbrev Colors := ℕ → ℕ
abbrev Choice := ℕ → Bool

def flip (g : Choice) : Choice := fun k => !g k

@[simp] theorem flip_flip (g : Choice) : flip (flip g) = g := by
  funext k
  simp [flip]

def down (c : Colors) (g : Choice) : Colors :=
  fun x => if g (c x) then 0 else c x + 1

def Cross (F : Bits) (c : Colors) (g : Choice) (s t : Set ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ t, F x y = g (c x) ∧ F y x = flip g (c y)

theorem Cross.symm {F c g s t} (h : Cross F c g s t) : Cross F c (flip g) t s := by
  intro y hy x hx
  simpa using (h x hx y hy).symm

/-- The choice at an internal node specifies the bits sent from the left.
The right child uses the complementary choice. -/
inductive Tree (F : Bits) : Colors → Set ℕ → Prop
  | leaf (c x) : Tree F c {x}
  | join {c s t} (g : Choice) (sep : Disjoint s t) (cross : Cross F c g s t)
      (left : Tree F (down c g) s) (right : Tree F (down c (flip g)) t) :
      Tree F c (s ∪ t)

def Keeps (F G : Bits) (s : Set ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, G x y = F x y

variable {F G : Bits} {c : Colors} {s t : Set ℕ} {g : Choice} {x y w : ℕ}

/-- A finer coloring gives at least as much freedom in the tree. -/
theorem Tree.change (h : Tree F c s) {d : Colors} (keep : Keeps F G s)
    (f : ℕ → ℕ) (recover : ∀ i ∈ s, f (d i) = c i) : Tree G d s := by
  induction h generalizing d f with
  | leaf => exact .leaf _ _
  | @join c s t g sep cross _ _ il ir =>
    let u := g ∘ f
    let lift : ℕ → ℕ := fun i => if i = 0 then 0 else f (i - 1) + 1
    refine .join u sep ?_ (il (d := down d u) ?_ lift ?_) (ir (d := down d (flip u)) ?_ lift ?_)
    · intro i hi j hj
      rw [keep i (.inl hi) j (.inr hj), keep j (.inr hj) i (.inl hi)]
      simpa only [u, Function.comp_apply, flip, recover i (.inl hi), recover j (.inr hj)]
        using cross i hi j hj
    · exact fun i hi j hj => keep i (.inl hi) j (.inl hj)
    · intro i hi
      simp only [down, u, Function.comp_apply, recover i (.inl hi)]
      split <;> simp [lift, recover i (.inl hi)]
    · exact fun i hi j hj => keep i (.inr hi) j (.inr hj)
    · intro i hi
      change lift (if (!g (f (d i))) then 0 else d i + 1) = if (!g (c i)) then 0 else c i + 1
      rw [recover i (.inr hi)]
      split <;> simp [lift, recover i (.inr hi)]

theorem Tree.copy (h : Tree F c s) {d : Colors} (same : ∀ i ∈ s, d i = c i)
    (keep : Keeps F G s) : Tree G d s := h.change keep id same

theorem glue (sep : Disjoint s t) (l : Tree F (down c g) s)
    (r : Tree G (down c (flip g)) t) :
    ∃ H, Tree H c (s ∪ t) ∧ Keeps F H s ∧ Keeps G H t ∧ Cross H c g s t := by
  classical
  let H : Bits := fun i j => if i ∈ s then
      if j ∈ s then F i j else g (c i)
    else if j ∈ s then flip g (c i) else G i j
  have out : ∀ i ∈ t, i ∉ s := fun i hi h => Set.disjoint_left.mp sep h hi
  have hl : Keeps F H s := fun i hi j hj => by simp [H, hi, hj]
  have hr : Keeps G H t := fun i hi j hj => by simp [H, out i hi, out j hj]
  have hc : Cross H c g s t := fun i hi j hj => by simp [H, hi, out j hj]
  exact ⟨H, .join g sep hc (l.copy (fun _ _ => rfl) hl) (r.copy (fun _ _ => rfl) hr), hl, hr, hc⟩

def Fresh (c : Colors) (s : Set ℕ) (w : ℕ) : Prop := ∀ i ∈ s, c i ≠ c w

def adjust (g : Choice) (k : ℕ) (b : Bool) : Choice := fun i => if i = k then b else g i

theorem graft (sep : Disjoint s t) (cross : Cross F c g s t)
    (r : Tree F (down c (flip g)) t) (wt : w ∉ t)
    {u : Choice} (hu : ∀ i ∈ s ∪ t, u (c i) = g (c i))
    (l : Tree G (down c u) (insert w s)) (keep : Keeps F G s) :
    ∃ H, Tree H c (insert w (s ∪ t)) ∧ Keeps F H (s ∪ t) ∧
      Keeps G H (insert w s) ∧ Cross H c u (insert w s) t := by
  have rt : Tree F (down c (flip u)) t := r.copy
    (fun i hi => by simp [down, flip, hu i (.inr hi)]) (fun _ _ _ _ => rfl)
  have ds : Disjoint (insert w s) t := by
    rw [Set.disjoint_left]
    rintro i (rfl | hi) h
    · exact wt h
    · exact Set.disjoint_left.mp sep hi h
  obtain ⟨H, tree, hl, hr, hc⟩ := glue ds l rt
  refine ⟨H, by rwa [← Set.insert_union], ?_, hl, hc⟩
  rintro i (hi | hi) j (hj | hj)
  · exact (hl i (.inr hi) j (.inr hj)).trans (keep i hi j hj)
  · exact (hc i (.inr hi) j hj).1.trans ((hu i (.inl hi)).trans (cross i hi j hj).1.symm)
  · rw [(hc j (.inr hj) i hi).2, (cross j hj i hi).2]
    simp [flip, hu i (.inr hi)]
  · exact hr i hi j hj

def Grow (F : Bits) (c : Colors) (s : Set ℕ) (w x : ℕ) (a b : Bool) : Prop :=
  ∃ G, Tree G c (insert w s) ∧ Keeps F G s ∧ G x w = a ∧ G w x = b

variable {a b : Bool}

/-- Put the new leaf next to `x`. If the two bits are opposite, the
insertion works even with a prescribed color already present in the tree. -/
private theorem growLeft (sep : Disjoint s t) (cross : Cross F c g s t)
    (r : Tree F (down c (flip g)) t)
    (ih : ∀ {d}, x ∈ s → w ∉ s → (∀ i ∈ s, (d : Colors) i = down c g i) →
      (a ≠ b ∨ Fresh d s w) → Grow F d s w x a b)
    (hx : x ∈ s) (hw : w ∉ s ∪ t) (ok : a ≠ b ∨ Fresh c (s ∪ t) w) :
    Grow F c (s ∪ t) w x a b := by
  let u := if a = b then adjust g (c w) false else g
  have same : ∀ i ∈ s ∪ t, u (c i) = g (c i) := by
    intro i hi
    by_cases h : a = b
    · simp [u, h, adjust, ok.resolve_left (not_not.mpr h) i hi]
    · simp [u, h]
  have next : a ≠ b ∨ Fresh (down c u) s w := by
    by_cases h : a = b
    · right
      intro i hi
      have ne := ok.resolve_left (not_not.mpr h) i (.inl hi)
      simp [u, h, down, adjust, ne]
      split <;> simp [ne]
    · exact .inl h
  obtain ⟨G, hg, k, h₁, h₂⟩ := ih hx (fun h => hw (.inl h))
    (fun i hi => by simp [down, same i (.inl hi)]) next
  obtain ⟨H, ht, k', e, _⟩ := graft sep cross r (fun h => hw (.inr h)) same hg k
  exact ⟨H, ht, k', (e x (.inr hx) w (.inl rfl)).trans h₁,
    (e w (.inl rfl) x (.inr hx)).trans h₂⟩

private theorem twinAux (h : Tree F c s) {d : Colors} (hx : x ∈ s) (hw : w ∉ s)
    (same : ∀ i ∈ s, d i = c i) (ok : a ≠ b ∨ Fresh d s w) :
    Grow F d s w x a b := by
  induction h generalizing d with
  | leaf c i =>
    obtain rfl : x = i := hx
    let u := adjust (fun _ => !a) (d w) b
    have left : u (d w) = b := by simp [u, adjust]
    have right : flip u (d x) = a := by
      by_cases eq : d x = d w
      · have ne := ok.resolve_right (fun f => f x (by simp) eq)
        rw [flip, eq, left]
        cases a <;> cases b <;> simp_all
      · simp [flip, u, adjust, eq]
    have ds : Disjoint {w} ({x} : Set ℕ) := by simpa using hw
    obtain ⟨H, tree, _, k, cross⟩ :=
      glue (c := d) (g := u) (F := F) (G := F) ds (.leaf _ w) (.leaf _ x)
    have e := cross w rfl x rfl
    exact ⟨H, tree, k, e.2.trans right, e.1.trans left⟩
  | @join c s t g sep cross l r il ir =>
    have cr : Cross F d g s t := by
      intro i hi j hj
      rw [same i (.inl hi), same j (.inr hj)]
      exact cross i hi j hj
    have eql : ∀ i ∈ s, down d g i = down c g i :=
      fun i hi => by simp [down, same i (.inl hi)]
    have eqr : ∀ i ∈ t, down d (flip g) i = down c (flip g) i :=
      fun i hi => by simp [down, same i (.inr hi)]
    rcases hx with hi | hi
    · exact growLeft sep cr (r.copy eqr (fun _ _ _ _ => rfl))
        (fun a₁ a₂ e => il a₁ a₂ (fun i h => (e i h).trans (eql i h))) hi hw ok
    · rw [Set.union_comm] at hw ok ⊢
      apply growLeft sep.symm cr.symm _ _ hi hw ok
      · rw [flip_flip]
        exact l.copy eql (fun _ _ _ _ => rfl)
      · intro d' a₁ a₂ e
        exact ir a₁ a₂ (fun i h => (e i h).trans (eqr i h))

/-- Insert a sibling of the whole subtree. Old leaves sending to the new
point form either the empty set or one color class, so we can recover all
the original colors after the split. -/
theorem Tree.above (h : Tree F c s) (hw : w ∉ s) (k : ℕ) (a b : Bool)
    (ok : ∀ i ∈ s, c i = c w → (if c i = k then a else false) = !b) :
    ∃ G, Tree G c (insert w s) ∧ Keeps F G s ∧
      ∀ i ∈ s, G i w = (if c i = k then a else false) ∧ G w i = b := by
  let u := adjust (fun i => if i = k then !a else true) (c w) b
  have bits (i) (hi : i ∈ s) : flip u (c i) = (if c i = k then a else false) := by
    by_cases e : c i = c w
    · rw [ok i hi e]
      simp [flip, u, adjust, e]
    · simp only [flip, u, adjust, ite_eq_right e]
      split <;> simp
  let recover : ℕ → ℕ := fun i => if i = 0 then k else i - 1
  have r : Tree F (down c (flip u)) s := by
    apply h.change (fun _ _ _ _ => rfl) recover
    intro i hi
    simp only [down, bits i hi]
    by_cases e : c i = k <;> cases a <;> simp [e, recover]
  have ds : Disjoint {w} s := by simpa using hw
  obtain ⟨G, tree, _, keep, cr⟩ := glue (F := F) ds (.leaf _ _) r
  refine ⟨G, tree, keep, fun i hi => ?_⟩
  have e := cr w rfl i hi
  exact ⟨e.2.trans (bits i hi), by simp [e.1, u, adjust]⟩

/-- The four prescribed bits, in pairs from each endpoint and back. -/
def Fill (F : Bits) (c : Colors) (s : Set ℕ) (w x y : ℕ) (a u b v : Bool) : Prop :=
  ∃ G, Tree G c (insert w s) ∧ Keeps F G s ∧
    G x w = a ∧ G w x = u ∧ G y w = b ∧ G w y = v

variable {u v : Bool}

theorem Fill.symm (h : Fill F c s w x y a u b v) : Fill F c s w y x b v a u := by
  obtain ⟨G, t, k, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨G, t, k, h₃, h₄, h₁, h₂⟩

def Side (p q a u b v : Bool) : Prop :=
  b = q ∧ (v = false ∨ a ≠ u ∨ (p = false ∧ a = true ∧ u = true))

/-- At the split separating the endpoints, put the witness on the left.
It can have a fresh color in that child, or enter color zero. In the last
case of `Side`, the endpoint has nonzero color and we use the entire
left subtree as the sibling of the new leaf. -/
private theorem sideLeft (sep : Disjoint s t) (cr : Cross F c g s t)
    (l : Tree F (down c g) s) (r : Tree F (down c (flip g)) t)
    (hx : x ∈ s) (hy : y ∈ t) (hw : w ∉ s ∪ t) (fresh : Fresh c (s ∪ t) w)
    (ok : Side (F x y) (F y x) a u b v) :
    Fill F c (s ∪ t) w x y a u b v := by
  let f := adjust g (c w) v
  have same : ∀ i ∈ s ∪ t, f (c i) = g (c i) :=
    fun i hi => by simp [f, adjust, fresh i hi]
  have fw : f (c w) = v := by simp [f, adjust]
  have ws : w ∉ s := fun h => hw (.inl h)
  let d := down c f
  have ld : Tree F d s := l.copy (fun i hi => by simp [d, down, same i (.inl hi)])
    (fun _ _ _ _ => rfl)
  have grow : Grow F d s w x a u := by
    rcases ok.2 with h | h | ⟨h, ha, hu⟩
    · apply twinAux ld hx ws (fun _ _ => rfl)
      right
      intro i hi
      simp only [d, down, fw, h]
      split <;> simp [fresh i (.inl hi)]
    · exact twinAux ld hx ws (fun _ _ => rfl) (.inl h)
    · subst a u
      have dx : d x ≠ 0 := by
        simp [d, down, same x (.inl hx), ← (cr x hx y hy).1, h]
      by_cases hv : v = false
      · apply twinAux ld hx ws (fun _ _ => rfl)
        right
        intro i hi
        simp only [d, down, fw, hv]
        split <;> simp [fresh i (.inl hi)]
      have dw : d w = 0 := by simp [d, down, fw, Bool.eq_true_of_not_eq_false hv]
      obtain ⟨G, tr, k, e⟩ := ld.above ws (d x) true true
        (fun i _ eq => by simp [eq, dw, Ne.symm dx])
      exact ⟨G, tr, k, by simpa using (e x hx).1, (e x hx).2⟩
  obtain ⟨G, tr, k, e₁, e₂⟩ := grow
  obtain ⟨H, tr', k', keep, cs⟩ := graft sep cr r (fun h => hw (.inr h)) same tr k
  have e := cs w (.inl rfl) y hy
  refine ⟨H, tr', k', (keep x (.inr hx) w (.inl rfl)).trans e₁,
    (keep w (.inl rfl) x (.inr hx)).trans e₂, ?_, e.1.trans fw⟩
  rw [e.2, ok.1, (cr x hx y hy).2]
  simp [flip, same y (.inr hy)]

private theorem liftFill (sep : Disjoint s t) (cr : Cross F c g s t)
    (r : Tree F (down c (flip g)) t) (hx : x ∈ s) (hy : y ∈ s)
    (hw : w ∉ s ∪ t) (fresh : Fresh c (s ∪ t) w)
    (ih : ∀ d : Colors, (∀ i ∈ s, d i = down c g i) → Fresh d s w →
      Fill F d s w x y a u b v) :
    Fill F c (s ∪ t) w x y a u b v := by
  let f := adjust g (c w) false
  have same : ∀ i ∈ s ∪ t, f (c i) = g (c i) :=
    fun i hi => by simp [f, adjust, fresh i hi]
  have fr : Fresh (down c f) s w := by
    intro i hi
    have h : f (c w) = false := by simp [f, adjust]
    simp only [down, h]
    split <;> simp [fresh i (.inl hi)]
  obtain ⟨G, tr, k, h₁, h₂, h₃, h₄⟩ :=
    ih (down c f) (fun i hi => by simp [down, same i (.inl hi)]) fr
  obtain ⟨H, tr', k', e, _⟩ := graft sep cr r (fun h => hw (.inr h)) same tr k
  exact ⟨H, tr', k', (e x (.inr hx) w (.inl rfl)).trans h₁, (e w (.inl rfl) x (.inr hx)).trans h₂,
    (e y (.inr hy) w (.inl rfl)).trans h₃, (e w (.inl rfl) y (.inr hy)).trans h₄⟩

/-- Follow both endpoints down the tree until the split separating them.
At every earlier split, send zero from the new point to keep its color fresh. -/
theorem Tree.side (h : Tree F c s) {d : Colors} (same : ∀ i ∈ s, d i = c i)
    (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) (hw : w ∉ s) (fresh : Fresh d s w)
    (ok : Side (F x y) (F y x) a u b v) : Fill F d s w x y a u b v := by
  induction h generalizing d with
  | leaf => exact (ne ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)).elim
  | @join c s t g sep cross l r il ir =>
    have cr : Cross F d g s t := by
      intro i hi j hj
      rw [same i (.inl hi), same j (.inr hj)]
      exact cross i hi j hj
    have eql : ∀ i ∈ s, down d g i = down c g i :=
      fun i hi => by simp [down, same i (.inl hi)]
    have eqr : ∀ i ∈ t, down d (flip g) i = down c (flip g) i :=
      fun i hi => by simp [down, same i (.inr hi)]
    have ld := l.copy (G := F) eql (fun _ _ _ _ => rfl)
    have rd := r.copy (G := F) eqr (fun _ _ _ _ => rfl)
    rcases hx with xs | xt <;> rcases hy with ys | yt
    · apply liftFill sep cr rd xs ys hw fresh
      exact fun _ e => il (fun i hi => (e i hi).trans (eql i hi)) xs ys (fun h => hw (.inl h))
    · exact sideLeft sep cr ld rd xs yt hw fresh ok
    · rw [Set.union_comm] at hw fresh ⊢
      exact sideLeft sep.symm cr.symm rd (by simpa using ld) xt ys hw fresh ok
    · rw [Set.union_comm] at hw fresh ⊢
      apply liftFill sep.symm cr.symm (by simpa using ld) xt yt hw fresh
      exact fun _ e => ir (fun i hi => (e i hi).trans (eqr i hi)) xt yt (fun h => hw (.inl h))

/-- Two distinct leaves that have the same color are joined by an arrow. -/
theorem Tree.arrow (h : Tree F c s) (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y)
    (eq : c x = c y) : F x y ≠ F y x := by
  induction h with
  | leaf => exact (ne ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)).elim
  | @join c s t g sep cr _ _ il ir =>
    rcases hx with xs | xt <;> rcases hy with ys | yt
    · exact il xs ys (by simp [down, eq])
    · rw [(cr x xs y yt).1, (cr x xs y yt).2, eq]
      simp [flip]
    · rw [(cr y ys x xt).2, (cr y ys x xt).1, eq]
      simp [flip]
    · exact ir xt yt (by simp [down, eq])

/-- The catalogue numbering uses `1, 2, 3, 4` for `a, b, r, r~`. -/
def code : CycleCode := ⟨5, IntegralAtom.convCode 2, 0x16fb3d0dbbda47a9fa135e6645041041⟩

def atom (p q : Bool) : ℕ :=
  if p then (if q then 1 else 3) else (if q then 4 else 2)

def lab (F : Bits) (i j : ℕ) : ℕ := if i = j then 0 else atom (F i j) (F j i)

theorem lab_lt (F : Bits) (i j : ℕ) : lab F i j < code.k := by
  unfold lab
  split
  · decide
  · exact (by decide : ∀ p q, atom p q < code.k) _ _

theorem lab_zero (F : Bits) (i j : ℕ) : lab F i j = 0 ↔ i = j := by
  simp [lab, show ∀ p q, atom p q ≠ 0 by decide]

theorem lab_conv (F : Bits) (i j : ℕ) : code.conv (lab F i j) = lab F j i := by
  by_cases eq : i = j
  · simp [eq, lab, code, IntegralAtom.convCode]
  · simp only [lab, eq, Ne.symm eq, ↓reduceIte]
    exact (by decide : ∀ p q, code.conv (atom p q) = atom q p) _ _

def Tri (F : Bits) (i j k : ℕ) : Prop :=
  code.cyc (lab F i j) (lab F j k) (lab F i k) = true

/-- A triangle meeting both children. Two bits sent towards the singleton
side can both be set only when the internal edge is an arrow. -/
private theorem mixed (sep : Disjoint s t) (cr : Cross F c g s t)
    (l : Tree F (down c g) s) {z : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ t)
    (ne : x ≠ y) : Tri F x y z ∧ Tri F x z y ∧ Tri F z x y := by
  have xz : x ≠ z := fun e => Set.disjoint_left.mp sep (e ▸ hx) hz
  have yz : y ≠ z := fun e => Set.disjoint_left.mp sep (e ▸ hy) hz
  have law : ∀ p q a b v : Bool, (a = true → b = true → p ≠ q) →
      code.cyc (atom p q) (atom b v) (atom a v) = true ∧
      code.cyc (atom a v) (atom v b) (atom p q) = true ∧
      code.cyc (atom v a) (atom p q) (atom v b) = true := by decide +kernel
  simp only [Tri, lab, xz, Ne.symm xz, yz, Ne.symm yz, ne, ↓reduceIte,
    (cr x hx z hz).1, (cr x hx z hz).2, (cr y hy z hz).1, (cr y hy z hz).2]
  exact law _ _ _ _ _ (fun a b => l.arrow hx hy ne (by simp [down, a, b]))

theorem Tree.triangle (h : Tree F c s) {z : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : Tri F x y z := by
  induction h with
  | leaf => exact (xy ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)).elim
  | join g sep cr l r il ir =>
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
    · exact il hx hy hz
    · exact (mixed sep cr l hx hy hz xy).1
    · exact (mixed sep cr l hx hz hy xz).2.1
    · exact (mixed sep.symm cr.symm r hy hz hx yz).2.2
    · exact (mixed sep cr l hy hz hx yz).2.2
    · exact (mixed sep.symm cr.symm r hx hz hy xz).2.1
    · exact (mixed sep.symm cr.symm r hx hy hz xy).1
    · exact ir hx hy hz

theorem net (law : code.Lawful) {n : ℕ} (h : Tree F id (Set.Iio n)) :
    code.IsNet n (lab F) where
  lt _ _ := lab_lt _ _ _
  eq_zero_iff _ _ := lab_zero _ _ _
  cyc {i j k} hi hj hk := by
    by_cases e : i = k
    · subst k
      rw [(lab_zero F i i).mpr rfl, law.cyc_zero_left (lab_lt ..) (lab_lt ..)]
    by_cases f : k = j
    · subst k
      rw [(lab_zero F j j).mpr rfl, law.cyc_zero_right (lab_lt ..) (lab_lt ..)]
    by_cases g : i = j
    · subst j
      rw [(lab_zero F i i).mpr rfl, law.cyc_zero (lab_lt ..) (lab_lt ..), lab_conv]
    exact h.triangle hi hk hj e g f

instance (p q a u b v : Bool) : Decidable (Side p q a u b v) := by
  unfold Side
  infer_instance

/-- The finite check selecting the position of the new leaf. The last
alternative puts a sibling above the root. -/
private theorem cases_of_cycle : ∀ p q a u b v : Bool,
    code.cyc (atom a u) (atom v b) (atom p q) = true →
    Side p q a u b v ∨ Side q p b v a u ∨ (u = v ∧ (a = false ∨ b = false)) := by
  decide +kernel

theorem Tree.fill (h : Tree F id s) (hx : x ∈ s) (hy : y ∈ s) (hw : w ∉ s)
    (ok : code.cyc (atom a u) (atom v b) (lab F x y) = true) :
    Fill F id s w x y a u b v := by
  have fresh : Fresh id s w := fun i hi e => hw ((show i = w from e) ▸ hi)
  by_cases ne : x = y
  · subst y
    rw [(lab_zero F x x).mpr rfl] at ok
    obtain ⟨rfl, rfl⟩ := (by decide +kernel : ∀ p q r t,
      code.cyc (atom p q) (atom t r) 0 = true → p = r ∧ q = t) _ _ _ _ ok
    obtain ⟨G, tr, k, e₁, e₂⟩ := twinAux (a := a) (b := u) h hx hw (fun _ _ => rfl) (.inr fresh)
    exact ⟨G, tr, k, e₁, e₂, e₁, e₂⟩
  rw [lab, ite_eq_right ne] at ok
  rcases cases_of_cycle _ _ _ _ _ _ ok with h₁ | h₂ | ⟨rfl, ha | hb⟩
  · exact h.side (fun _ _ => rfl) hx hy ne hw fresh h₁
  · exact (h.side (fun _ _ => rfl) hy hx (Ne.symm ne) hw fresh h₂).symm
  · obtain ⟨G, tr, k, e⟩ := h.above hw y b u (fun i hi eq => (fresh i hi eq).elim)
    exact ⟨G, tr, k, by simpa [ne, ha] using (e x hx).1, (e x hx).2,
      by simpa using (e y hy).1, (e y hy).2⟩
  · obtain ⟨G, tr, k, e⟩ := h.above hw x a u (fun i hi eq => (fresh i hi eq).elim)
    exact ⟨G, tr, k, by simpa using (e x hx).1, (e x hx).2,
      by simpa [Ne.symm ne, hb] using (e y hy).1, (e y hy).2⟩

private theorem bits {i : ℕ} (hi : i < code.k) (hn : i ≠ 0) : ∃ a u, i = atom a u :=
  (by decide +kernel : ∀ j < 5, j ≠ 0 → ∃ a u, j = atom a u) i hi hn

open Patches

/-- Number the leaves by order of insertion. One extension adds at most
one leaf, so the existing network limit construction applies. -/
theorem exists_rep (law : code.Lawful) : ∃ X : Type, Nonempty X ∧ Nonempty (code.Rep X) := by
  let good (S : Table) := ∃ F, Tree F id (Set.Iio S.size) ∧ S.lab = lab F
  refine exists_rep_of_extensions code law good ?_ ?_ ?_
  · let F : Bits := fun _ _ => false
    refine ⟨⟨1, lab F⟩, ⟨F, ?_, rfl⟩, Nat.zero_lt_one⟩
    have eq : Set.Iio (1 : ℕ) = {0} := by ext i; simp
    change Tree F id (Set.Iio 1)
    rw [eq]
    exact .leaf _ _
  · rintro S ⟨F, h, eq⟩
    rw [eq]
    exact net law h
  rintro ⟨n, L⟩ ⟨F, h, eq⟩ i j a b
  change L = lab F at eq
  subst L
  change Tree F id (Set.Iio n) at h
  by_cases req : i < n ∧ j < n ∧ a < code.k ∧ b < code.k ∧ code.cyc a b (lab F i j) = true
  · obtain ⟨hi, hj, ha, hb, cyc⟩ := req
    by_cases az : a = 0
    · subst a
      have e := (law.cyc_zero_left hb (lab_lt ..)).mp cyc
      exact ⟨_, ⟨F, h, rfl⟩, Table.Extends.refl _, fun _ _ _ _ _ =>
        ⟨i, hi, (lab_zero F i i).mpr rfl, e⟩⟩
    by_cases bz : b = 0
    · subst b
      have e := (law.cyc_zero_right ha (lab_lt ..)).mp cyc
      exact ⟨_, ⟨F, h, rfl⟩, Table.Extends.refl _, fun _ _ _ _ _ =>
        ⟨j, hj, e, (lab_zero F j j).mpr rfl⟩⟩
    obtain ⟨p, q, rfl⟩ := bits ha az
    obtain ⟨r, t, rfl⟩ := bits hb bz
    obtain ⟨G, tr, keep, e₁, e₂, e₃, e₄⟩ :=
      h.fill (x := i) (y := j) (w := n) hi hj (lt_irrefl n) cyc
    have eq : insert n (Set.Iio n) = Set.Iio (n + 1) := by
      ext m
      simp only [Set.mem_insert_iff, Set.mem_Iio]
      omega
    rw [eq] at tr
    refine ⟨⟨n + 1, lab G⟩, ⟨G, tr, rfl⟩, ⟨Nat.le_succ _, ?_⟩, fun _ _ _ _ _ =>
      ⟨n, Nat.lt_succ_self _, ?_, ?_⟩⟩
    · intro x hx y hy
      change lab G x y = lab F x y
      simp only [lab, keep x hx y hy, keep y hy x hx]
    · change lab G i n = _
      simp [lab, hi.ne, e₁, e₂]
    · change lab G n j = _
      simp [lab, hj.ne', e₃, e₄]
  · exact ⟨_, ⟨F, h, rfl⟩, Table.Extends.refl _, fun hi hj ha hb e =>
      (req ⟨hi, hj, ha, hb, e⟩).elim⟩

end Cslib.RelationAlgebra.RA365

namespace Cslib.RelationAlgebra.IntegralAtom

theorem representable_of_tree365 {g : Finset (Cycle (Fin 2) (Fin 1))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin 2) (Fin 1))))]
    (eq : (cycleCode g).mask = RA365.code.mask) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin 2) (Fin 1))))) := by
  have e : cycleCode g = RA365.code := by
    exact congrArg (fun m => CycleCode.mk 5 (convCode 2) m) eq
  have law := (cycleCodeSound g).lawful
  apply (cycleCodeSound g).representable_iff.mpr
  rw [e] at law ⊢
  obtain ⟨X, hX, hR⟩ := RA365.exists_rep law
  exact ⟨X, hX, hR⟩

end Cslib.RelationAlgebra.IntegralAtom
