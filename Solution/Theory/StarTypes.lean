/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Types of points over a frame

This file excludes a configuration of five points `v 0, …, v 4` of a representation of a code
`C` with five atoms (a `FourFrame` for the table `M` of their atoms) by looking at the *types*
of the other points: the type of a point `x` is the word of the five atoms from `v i` to `x`
(`obs`). Only finitely many words are possible (`admissible`), and they are numbered
(`words`, `pick`), so that the representation gives a map from its points to the numbers below
`m`. A table `A` gives, for two types `p`, `q` and an atom `c`, whether a point of type `p` may
have the atom `c` to a point of type `q`; `Holds` says that the representation respects it.

A `TypeScript` refines such tables until a contradiction: a `step` removes from the table the
atoms `c` between types `p` and `q` that have no witness for some cycle `(a, b, c)` in the
table (`admits`), keeping the types `keep` that may occur; `branch` picks a witness of a cycle
on the pair of two types that are known to occur (`anchors`) and follows each of its possible
types; `dead` ends at a type that is known to occur but has become impossible (`alive`).
`TypeScript.check` checks a script, and `false_of_check` is its soundness.

The method is due to another agent of this project, whose proofs wrote each step as a theorem.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded

/-- A word of five atoms. -/
abbrev Word := Fin 5 → Fin 5

/-- The word of the digits of `z` in base 5. -/
def decode (z : ℕ) (i : Fin 5) : Fin 5 := Fin.ofNat 5 (z / 5 ^ i.val)

/-- The position of a word, as a number in base 5. -/
def wordIndex (w : Word) : ℕ :=
  (w 0).val + 5 * ((w 1).val + 5 * ((w 2).val + 5 * ((w 3).val + 5 * (w 4).val)))

/-- The number in the field of 7 bits of `packed` at the position of the word. -/
def lookup (packed : ℕ) (w : Word) : ℕ := (packed >>> (7 * wordIndex w)) % 128

/-- A table of types: entry `5 * p + c` is the set of the types `q` to which a point of type `p`
may have the atom `c`. -/
abbrev Rows := Bank ℕ

/-- The set of types to which a point of type `p` may have the atom `c`. -/
def row (A : Rows) (p c : ℕ) : ℕ := A.read (5 * p + c)

/-- A point of type `p` may have the atom `c` to a point of type `q`. -/
def typeEdge (A : Rows) (p c q : ℕ) : Bool := (row A p c).testBit q

variable {C : CycleCode} {X : Type*} (R : C.Rep X) (tag : X → ℕ)

/-- The representation respects the table `A` under the map `tag` from points to types. -/
def Holds (A : Rows) : Prop := ∀ x y, typeEdge A (tag x) (R.L x y) (tag y) = true

/-- The types `K` occur. -/
def Occur (K : List ℕ) : Prop := ∀ i ∈ K, ∃ x, tag x = i

/-- The type `p` may still occur, given that the types `K` occur: it may have the identity atom to
itself, and some atom to each type of `K`. -/
def alive (A : Rows) (K : List ℕ) (p : ℕ) : Bool :=
  typeEdge A p 0 p && K.all (fun q => !allN 5 (fun c => !typeEdge A p c q))

theorem alive_of_holds {A K} (h : Holds R tag A) (k : C.k = 5) (real : Occur tag K) (x : X) :
    alive A K (tag x) = true := by
  simp only [alive, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
  refine ⟨?_, ?_⟩
  · simpa only [(R.eq_zero_iff x x).2 rfl] using h x x
  · intro p hp
    obtain ⟨y, rfl⟩ := real p hp
    cases e : allN 5 (fun c => !typeEdge A (tag x) c (tag y))
    · rfl
    · have := allN_ok e (k ▸ R.lt x y)
      simp [h x y] at this

/-- Every cycle `(a, b, c)` has a witness of a type `t` with the atom `a` from `p` and `b` from
`q`. -/
def admits (C : CycleCode) (A : Rows) (p q c : ℕ) : Bool :=
  allN 5 fun a => allN 5 fun b => !C.cyc a b c || !Nat.beq (Nat.land (row A p a) (row A q b)) 0

theorem admits_of_holds {A} (h : Holds R tag A) (k : C.k = 5)
    (sym : ∀ x y, R.L x y = R.L y x) (x y : X) : admits C A (tag x) (tag y) (R.L x y) = true := by
  unfold admits
  refine allN_intro fun a ha => allN_intro fun b hb => ?_
  cases cy : C.cyc a b (R.L x y)
  · rfl
  obtain ⟨z, h₁, h₂⟩ := R.wit x y a b (k ▸ ha) (k ▸ hb) cy
  have t := h x z
  have u := h y z
  rw [h₁] at t
  rw [sym y z, h₂] at u
  simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true']
  cases e : Nat.beq (Nat.land (row A (tag x) a) (row A (tag y) b)) 0
  · rfl
  · have bit := congrArg (fun k : ℕ => k.testBit (tag z)) (Nat.eq_of_beq_eq_true e)
    simp only [typeEdge] at bit t u
    simp [t, u] at bit

/-- Row `(p, c)` of `B` contains that of `A` restricted to `keep`. -/
def fast (A B : Rows) (keep p c : ℕ) : Bool :=
  Nat.beq (Nat.lor (Nat.land (row A p c) keep) (row B p c)) (row B p c)

/-- The table `B` refines `A` on the types `keep`: each entry of `A` between two types of `keep`
is in `B` or has a cycle without a witness. -/
def stepOk (C : CycleCode) (m : ℕ) (A B : Rows) (keep : ℕ) : Bool :=
  allN m fun p => !keep.testBit p || allN 5 fun c => fast A B keep p c ||
    allN m fun q => !keep.testBit q || !typeEdge A p c q || typeEdge B p c q ||
      !admits C A p q c

/-- The types that may occur are in `keep`. -/
def keepOk (m : ℕ) (A : Rows) (K : List ℕ) (keep : ℕ) : Bool :=
  allN m fun p => !alive A K p || keep.testBit p

theorem holds_of_stepOk {A B K m keep} (h : Holds R tag A) (k : C.k = 5)
    (sym : ∀ x y, R.L x y = R.L y x) (lt : ∀ x, tag x < m) (real : Occur tag K)
    (kept : keepOk m A K keep = true) (ok : stepOk C m A B keep = true) : Holds R tag B := by
  intro x y
  have kp (x : X) : keep.testBit (tag x) = true := by
    have e := allN_ok kept (lt x)
    simpa [alive_of_holds R tag h k real x] using e
  have e := allN_ok ok (lt x)
  simp only [kp x, Bool.not_true, Bool.false_or] at e
  rcases Bool.or_eq_true_iff.mp (allN_ok e (k ▸ R.lt x y)) with f | e
  · have eq : (row A (tag x) (R.L x y) &&& keep ||| row B (tag x) (R.L x y)) =
        row B (tag x) (R.L x y) := Nat.eq_of_beq_eq_true f
    have bv := congrArg (fun v : ℕ => v.testBit (tag y)) eq
    have old : (row A (tag x) (R.L x y)).testBit (tag y) = true := h x y
    simp only [Nat.testBit_or, Nat.testBit_and, old, kp y, Bool.and_self, Bool.true_or] at bv
    exact bv.symm
  · have e := allN_ok e (lt y)
    simp only [kp y, h x y, admits_of_holds R tag h k sym x y, Bool.not_true, Bool.false_or,
      Bool.or_false] at e
    exact e

/-- A proof that a table is contradictory. -/
inductive TypeScript where
  /-- The type `i` is known to occur, but is not `alive`. -/
  | dead (i : ℕ)
  /-- Refine the table to `B` on the types `keep`, and go on. -/
  | step (B : Rows) (keep : ℕ) (next : TypeScript)
  /-- The atom from type `p` to type `q` is `c`, and `(a, b, c)` is a cycle: its witness has one
  of the types of `cases`, which then occurs; go on with each case. -/
  | branch (p q a b c : ℕ) (cases : List (ℕ × TypeScript))

mutual

/-- Check a script for the table `A`, the number `m` of types and the types `K` that occur. -/
def TypeScript.check (C : CycleCode) (m : ℕ) : TypeScript → Rows → List ℕ → Bool
  | .dead i, A, K => K.contains i && !alive A K i
  | .step B keep s, A, K => keepOk m A K keep && stepOk C m A B keep && s.check C m B K
  | .branch p q a b c cs, A, K =>
    K.contains p && K.contains q && decide (a < 5 ∧ b < 5) && C.cyc a b c &&
      allN 5 (fun d => Nat.beq d c || !typeEdge A p d q) &&
      allN m (fun t => !(typeEdge A p a t && typeEdge A q b t) ||
        TypeScript.checkCases C m cs A K t)

/-- Some case of the list is the type `t`, and its script checks. -/
def TypeScript.checkCases (C : CycleCode) (m : ℕ) :
    List (ℕ × TypeScript) → Rows → List ℕ → ℕ → Bool
  | [], _, _, _ => false
  | (u, s) :: rest, A, K, t =>
    (Nat.beq u t && s.check C m A (t :: K)) || TypeScript.checkCases C m rest A K t

end

mutual

theorem TypeScript.false_of_check {C : CycleCode} {X : Type*} (R : C.Rep X) (tag : X → ℕ)
    (k : C.k = 5) (sym : ∀ x y, R.L x y = R.L y x) {m : ℕ} (lt : ∀ x, tag x < m) :
    ∀ (s : TypeScript) {A : Rows} {K : List ℕ}, Holds R tag A → Occur tag K →
      s.check C m A K = true → False
  | .dead i, A, K, h, real, ok => by
    simp only [TypeScript.check, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at ok
    obtain ⟨x, rfl⟩ := real i ok.1
    have := alive_of_holds R tag h k real x
    rw [ok.2] at this
    exact Bool.false_ne_true this
  | .step B keep s, A, K, h, real, ok => by
    simp only [TypeScript.check, Bool.and_eq_true] at ok
    exact TypeScript.false_of_check R tag k sym lt s
      (holds_of_stepOk R tag h k sym lt real ok.1.1 ok.1.2) real ok.2
  | .branch p q a b c cs, A, K, h, real, ok => by
    simp only [TypeScript.check, Bool.and_eq_true, List.contains_iff_mem,
      decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨mp, mq⟩, ha, hb⟩, cy⟩, forced⟩, cover⟩ := ok
    obtain ⟨x, rfl⟩ := real p mp
    obtain ⟨y, rfl⟩ := real q mq
    have col : R.L x y = c := by
      have e := allN_ok forced (k ▸ R.lt x y)
      simp only [h x y, Bool.not_true, Bool.or_false] at e
      exact Nat.eq_of_beq_eq_true e
    obtain ⟨w, e, g⟩ := R.wit x y a b (k ▸ ha) (k ▸ hb) (col ▸ cy)
    have c₁ := allN_ok cover (lt w)
    have t₁ := h x w
    have t₂ := h y w
    rw [e] at t₁
    rw [sym y w, g] at t₂
    simp only [t₁, t₂, Bool.and_self, Bool.not_true, Bool.false_or] at c₁
    have real' : Occur tag (tag w :: K) := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨w, rfl⟩
      · exact real i hi
    exact TypeScript.false_of_checkCases R tag k sym lt cs h real' c₁

theorem TypeScript.false_of_checkCases {C : CycleCode} {X : Type*} (R : C.Rep X)
    (tag : X → ℕ) (k : C.k = 5) (sym : ∀ x y, R.L x y = R.L y x) {m : ℕ}
    (lt : ∀ x, tag x < m) :
    ∀ (cs : List (ℕ × TypeScript)) {A : Rows} {K : List ℕ} {t : ℕ}, Holds R tag A →
      Occur tag (t :: K) → TypeScript.checkCases C m cs A K t = true → False
  | [], _, _, _, _, _, ok => Bool.false_ne_true ok
  | (u, s) :: rest, A, K, t, h, real, ok => by
    simp only [TypeScript.checkCases, Bool.or_eq_true, Bool.and_eq_true] at ok
    rcases ok with ⟨_, ok⟩ | ok
    · exact TypeScript.false_of_check R tag k sym lt s h real ok
    · exact TypeScript.false_of_checkCases R tag k sym lt rest h real ok

end

/-- Five points `v 0, …, v 4` with the atoms `M i j` between them, such that the points with the
atom `s` from `v 0` are among `v 1, …, v 4`. -/
structure FourFrame {C : CycleCode} {X : Type*} (R : C.Rep X) (s : ℕ)
    (table : Fin 5 → Fin 5 → Fin 5) where
  /-- The five points. -/
  v : Fin 5 → X
  edges : ∀ i j, R.L (v i) (v j) = table i j
  full : ∀ z, R.L (v 0) z = s → ∃ i : Fin 4, z = v i.succ

/-- The word of a point `x` and a frame `B`: the atoms from the points of the frame to `x`. -/
def obs {C : CycleCode} {X : Type*} {R : C.Rep X} (k : C.k = 5) {s table}
    (B : FourFrame R s table) (x : X) : Word :=
  fun i => ⟨_, k ▸ R.lt (B.v i) x⟩

/-- The words that a point may have over a frame with the atoms `table`: the triangles with the
points of the frame are cycles, and the witnesses of the cycles `(s, b, c)` on the pair from
`v 0` are points of the frame. -/
def admissible (C : CycleCode) (s : ℕ) (table : Fin 5 → Fin 5 → Fin 5) (w : Word) : Prop :=
  (∀ i j, C.cyc (table i j) (w j) (w i) = true) ∧
  (∀ b : Fin 5, C.cyc s b (w 0) = true → ∃ h : Fin 4, w h.succ = b)

instance (C : CycleCode) (s : ℕ) (table : Fin 5 → Fin 5 → Fin 5) (w : Word) :
    Decidable (admissible C s table w) := by
  unfold admissible
  infer_instance

/-- Two types `p` and `q` and an atom `c` are compatible with the frame: `c` is the identity only
when the types are equal, and the triangles with the points of the frame are cycles. -/
def compatible (words : ℕ → Word) (C : CycleCode) (p q c : ℕ) : Bool :=
  (!Nat.beq c 0 || Nat.beq p q) &&
    allN 5 (fun j => C.cyc (words p (Fin.ofNat 5 j)) c (words q (Fin.ofNat 5 j)))

/-- The table `A` contains every compatible entry between types below `m`. -/
def boundOk (words : ℕ → Word) (C : CycleCode) (m : ℕ) (A : Rows) : Bool :=
  allN m fun p => allN m fun q => allN 5 fun c => !compatible words C p q c || typeEdge A p c q

/-- A frame with the atoms `table` is impossible when the types `words p` for `p < m`, numbered
back by `pick`, contain the admissible words, the table `A` contains every compatible entry,
the first five types occur at the points of the frame, and the script checks. -/
theorem false_of_fourFrame {C : CycleCode} {X : Type*} (R : C.Rep X) (k : C.k = 5)
    (sym : ∀ x y, R.L x y = R.L y x) {s : ℕ} (hs : s < 5) {table : Fin 5 → Fin 5 → Fin 5}
    (B : FourFrame R s table) (m : ℕ) (pick : Word → ℕ)
    (words : ℕ → Word) (A : Rows) (script : TypeScript)
    (roundtrip : ∀ a b c d e : Fin 5, admissible C s table ![a, b, c, d, e] →
      pick ![a, b, c, d, e] < m ∧ words (pick ![a, b, c, d, e]) = ![a, b, c, d, e])
    (bound : boundOk words C m A = true)
    (frame : ∀ j : Fin 5, pick (fun u => table u j) = j.val)
    (ok : script.check C m A [0, 1, 2, 3, 4] = true) : False := by
  have legal (x : X) : admissible C s table (obs k B x) := by
    constructor
    · intro i j
      have h := R.cyc (B.v i) x (B.v j)
      rw [B.edges] at h
      exact h
    · intro b h
      obtain ⟨z, p, q⟩ := R.wit (B.v 0) x s b (by rw [k]; exact hs) (by rw [k]; exact b.isLt) h
      obtain ⟨i, rfl⟩ := B.full z p
      exact ⟨i, Fin.ext q⟩
  have eta (t : Word) : ![t 0, t 1, t 2, t 3, t 4] = t := by
    funext i
    fin_cases i <;> rfl
  have rt (x : X) := roundtrip _ _ _ _ _ (by rw [eta]; exact legal x)
  simp only [eta] at rt
  let tag (x : X) := pick (obs k B x)
  have lt (x : X) : tag x < m := (rt x).1
  have init : Holds R tag A := by
    intro x y
    have lxy : R.L x y < 5 := k ▸ R.lt x y
    have e := allN_ok (allN_ok (allN_ok bound (lt x)) (lt y)) lxy
    have comp : compatible words C (tag x) (tag y) (R.L x y) = true := by
      simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨?_, allN_intro fun j hj => ?_⟩
      · cases h : Nat.beq (R.L x y) 0
        · exact .inl rfl
        · rw [(R.eq_zero_iff _ _).1 (Nat.eq_of_beq_eq_true h)]
          exact .inr (Nat.beq_refl _)
      · simp only [tag, (rt x).2, (rt y).2]
        have := R.cyc (B.v ⟨j, hj⟩) y x
        simpa [obs, Fin.ofNat, Nat.mod_eq_of_lt hj] using this
    simpa [comp] using e
  have real : Occur tag [0, 1, 2, 3, 4] := by
    have at_frame (j : Fin 5) : tag (B.v j) = j.val := by
      have eq : obs k B (B.v j) = fun u => table u j := by
        funext u
        exact Fin.ext (B.edges _ _)
      simp only [tag, eq, frame]
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, at_frame 0⟩
    · exact ⟨_, at_frame 1⟩
    · exact ⟨_, at_frame 2⟩
    · exact ⟨_, at_frame 3⟩
    · exact ⟨_, at_frame 4⟩
  exact script.false_of_check R tag k sym lt init real ok

end Bounded

end Cslib.RelationAlgebra
