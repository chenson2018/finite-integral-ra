/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.CycleCode

/-!
# Refutations of representability

In a representation of a finite integral relation algebra, every cycle `(a, b, c)` on a pair of
points labelled `c` is witnessed by a third point. A *refutation* starts from a single point and
repeatedly names such a cycle on the finite network found so far. The witness is labelled in one
of finitely many consistent ways, each giving a larger network, and the refutation continues with
each of them. If this ends, with a cycle that has no consistent witness on every branch, then the
algebra has no representation. A refutation may also remove a point from a network, since a
network that occurs in a representation still occurs after removing a point.

A refutation is given as the list of its steps, in depth-first order.
`CycleCode.refute` checks it, and `IntegralAtom.not_representable_of_refutation` concludes that
the complex algebra is not representable. A longer refutation is given as a list of lemmas, which
`CycleCode.refuteLemmas` checks, with the conclusion `IntegralAtom.not_representable_of_lemmas`.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace CycleCode

variable (C : CycleCode)

/-- The extension of a network on the points below `n` by the point `n`, where `lab` lists the
labels of the edges from the old points to the new one. -/
def addPoint (n : ℕ) (N : ℕ → ℕ → ℕ) (lab : List ℕ) : ℕ → ℕ → ℕ := fun x y =>
  if x < n then (if y < n then N x y else lab.getD x 0)
  else (if y < n then C.conv (lab.getD y 0) else 0)

/-- Whether `x` can label the edge from the point `t` to a new point that witnesses the cycle
`(a, b, N i j)`, given the labels `l` of the edges from the points below `t`. -/
def okLabel (N : ℕ → ℕ → ℕ) (i j a b : ℕ) (l : List ℕ) (t x : ℕ) : Bool :=
  (!decide (t = i) || decide (x = a)) && (!decide (t = j) || decide (C.conv x = b)) &&
    (List.range t).all fun s => C.cyc (N s t) x (l.getD s 0)

/-- The consistent labellings of the edges from the points below `t` to a new point that
witnesses the cycle `(a, b, N i j)`. -/
def partials (N : ℕ → ℕ → ℕ) (i j a b : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | t + 1 => (partials N i j a b t).flatMap fun l =>
      (List.range C.k).filterMap fun x =>
        if C.okLabel N i j a b l t x then some (l ++ [x]) else none

/-- A step of a refutation. -/
inductive RefStep where
  /-- Witness the cycle `(a, b, c)` on the edge from the point `i` to the point `j`, which is
  labelled `c`. -/
  | witness (i j a b : ℕ)
  /-- Remove the point `t`. -/
  | drop (t : ℕ)

/-- The network obtained by removing the point `t`. -/
def dropPoint (N : ℕ → ℕ → ℕ) (t : ℕ) : ℕ → ℕ → ℕ :=
  fun x y => N (if x < t then x else x + 1) (if y < t then y else y + 1)

/-- Check a refutation: `prog` lists the steps, and the stack holds the networks that remain to be
refuted. Each step applies to the network on top of the stack. -/
def refuteAux : ℕ → List (ℕ × (ℕ → ℕ → ℕ)) → List RefStep → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | _ + 1, _ :: _, [] => false
  | f + 1, (n, N) :: stack, .witness i j a b :: prog =>
    decide (i < n) && decide (j < n) && decide (a < C.k) && decide (b < C.k) &&
      C.cyc a b (N i j) &&
      refuteAux f (((C.partials N i j a b n).map fun lab => (n + 1, C.addPoint n N lab)) ++ stack)
        prog
  | f + 1, (n, N) :: stack, .drop t :: prog =>
    refuteAux f ((n - 1, dropPoint N t) :: stack) prog

/-- Check a refutation, starting from the network on a single point. -/
def refute (prog : List RefStep) : Bool :=
  C.refuteAux (prog.length + 1) [(1, fun _ _ => 0)] prog

variable {C}

/-- The network `N` on the points below `n` occurs in the representation `R`. -/
def Rep.Embeds {X : Type*} (R : C.Rep X) (n : ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∃ p : ℕ → X, ∀ x < n, ∀ y < n, R.L (p x) (p y) = N x y

private theorem getD_map_range (v : ℕ → ℕ) {s t : ℕ} (h : s < t) :
    ((List.range t).map v).getD s 0 = v s := by
  simp [h]

/-- The true labels of the edges to a witness are among the labellings that are enumerated. -/
private theorem map_mem_partials {N : ℕ → ℕ → ℕ} {i j a b : ℕ} (v : ℕ → ℕ) (hv : ∀ s, v s < C.k)
    (hi : v i = a) (hj : C.conv (v j) = b) (n : ℕ)
    (hcyc : ∀ t < n, ∀ s < t, C.cyc (N s t) (v t) (v s) = true) :
    ∀ t ≤ n, (List.range t).map v ∈ C.partials N i j a b t := by
  intro t
  induction t with
  | zero => exact fun _ => List.mem_singleton.mpr rfl
  | succ t ih =>
    intro ht
    rw [partials, List.mem_flatMap]
    refine ⟨_, ih (Nat.le_of_succ_le ht), ?_⟩
    rw [List.mem_filterMap]
    refine ⟨v t, List.mem_range.mpr (hv t), ?_⟩
    have hok : C.okLabel N i j a b ((List.range t).map v) t (v t) = true := by
      simp only [okLabel, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, List.mem_range]
      refine ⟨⟨?_, ?_⟩, fun s hs => ?_⟩
      · by_cases h : t = i
        · exact .inr (h ▸ hi)
        · exact .inl h
      · by_cases h : t = j
        · exact .inr (h ▸ hj)
        · exact .inl h
      · rw [getD_map_range v hs]
        exact hcyc t ht s hs
    rw [hok, List.range_succ, List.map_append]
    rfl

/-- If a network occurs in a representation, then so does one of its extensions by a point that
witnesses a given cycle. -/
theorem Rep.exists_embeds_addPoint (hC : C.Lawful) {X : Type*} (R : C.Rep X) {n : ℕ}
    {N : ℕ → ℕ → ℕ} {i j a b : ℕ} (hi : i < n) (hj : j < n) (ha : a < C.k) (hb : b < C.k)
    (hab : C.cyc a b (N i j) = true) (h : R.Embeds n N) :
    ∃ lab ∈ C.partials N i j a b n, R.Embeds (n + 1) (C.addPoint n N lab) := by
  obtain ⟨p, hp⟩ := h
  rw [← hp i hi j hj] at hab
  obtain ⟨z, hz₁, hz₂⟩ := R.wit (p i) (p j) a b ha hb hab
  have hmem := map_mem_partials (N := N) (fun s => R.L (p s) z) (fun s => R.lt _ _) hz₁
    (by rw [← R.L_conv hC, hz₂]) n
    (fun t ht s hs => by
      rw [← hp s (hs.trans ht) t ht]
      exact R.cyc (p s) z (p t)) n (Nat.le_refl n)
  refine ⟨_, hmem, fun x => if x < n then p x else z, fun x _ y _ => ?_⟩
  by_cases hx : x < n <;> by_cases hy : y < n
  · simp only [addPoint, hx, hy, ↓reduceIte]
    exact hp x hx y hy
  · simp only [addPoint, hx, hy, ↓reduceIte]
    exact (getD_map_range (fun s => R.L (p s) z) hx).symm
  · simp only [addPoint, hx, hy, ↓reduceIte]
    rw [getD_map_range (fun s => R.L (p s) z) hy]
    exact R.L_conv hC _ _
  · simp only [addPoint, hx, hy, ↓reduceIte]
    exact R.L_self z

/-- If `refuteAux` succeeds, then none of the networks on the stack occurs in a
representation. -/
private theorem not_embeds_of_refuteAux (hC : C.Lawful) {X : Type*} (R : C.Rep X) (f : ℕ) :
    ∀ (stack : List (ℕ × (ℕ → ℕ → ℕ))) (prog : List RefStep),
      C.refuteAux f stack prog = true → ∀ S ∈ stack, ¬R.Embeds S.1 S.2 := by
  induction f with
  | zero =>
    intro stack prog h S hS
    cases stack with
    | nil => simp at hS
    | cons _ _ => simp [refuteAux] at h
  | succ f ih =>
    intro stack prog h S hS
    cases stack with
    | nil => simp at hS
    | cons S₀ stack =>
      obtain ⟨n, N⟩ := S₀
      cases prog with
      | nil => simp [refuteAux] at h
      | cons d prog =>
        cases d with
        | witness i j a b =>
          simp only [refuteAux, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨⟨⟨hi, hj⟩, ha⟩, hb⟩, hab⟩, h⟩ := h
          have ih := ih _ _ h
          rcases List.mem_cons.mp hS with rfl | hS
          · intro hN
            obtain ⟨lab, hlab, hE⟩ := R.exists_embeds_addPoint hC hi hj ha hb hab hN
            exact ih (n + 1, C.addPoint n N lab)
              (List.mem_append_left _ (List.mem_map.mpr ⟨_, hlab, rfl⟩)) hE
          · exact ih S (List.mem_append_right _ hS)
        | drop t =>
          have ih := ih _ _ (by simpa only [refuteAux] using h)
          rcases List.mem_cons.mp hS with rfl | hS
          · rintro ⟨p, hp⟩
            change ∀ x < n, ∀ y < n, R.L (p x) (p y) = N x y at hp
            refine ih (n - 1, dropPoint N t) (List.mem_cons_self ..)
              ⟨fun x => p (if x < t then x else x + 1), fun x hx y hy => ?_⟩
            exact hp _ (by split_ifs <;> omega) _ (by split_ifs <;> omega)
          · exact ih S (List.mem_cons_of_mem _ hS)

/-- A code with a refutation has no network on a nonempty type. -/
theorem not_rep_of_refute (hC : C.Lawful) {prog : List RefStep}
    (h : C.refute prog = true) {X : Type*} [Nonempty X] (R : C.Rep X) : False := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact not_embeds_of_refuteAux hC R _ _ _ h (1, fun _ _ => 0) (List.mem_singleton.mpr rfl)
    ⟨fun _ => x, fun _ _ _ _ => R.L_self x⟩

/-! ### Refutations with lemmas

A longer refutation is given as a list of lemmas. Each lemma is a network that occurs in no
representation: every consistent extension of it by a witness of a named cycle contains an earlier
lemma. The last lemma is the network on a single point. -/

/-- A lemma of a refutation: a network, given by its number of points and by its table of labels
packed in a number, the cycle `(a, b, c)` to witness on its edge `i → j`, and for each consistent
labelling of the edges to the witness, in lexicographic order, an earlier lemma together with the
points of the extended network that form a copy of it. The earlier lemma is given by how far back
it is in the list: `0` is the lemma just before. -/
structure RefLemma where
  /-- The number of points of the network. -/
  n : ℕ
  /-- The table of labels of the network: the label of the edge from `x` to `y` is the digit
  `8 * x + y` in base 8. -/
  code : ℕ
  /-- The source of the edge. -/
  i : ℕ
  /-- The target of the edge. -/
  j : ℕ
  /-- The label of the edge from `i` to the witness. -/
  a : ℕ
  /-- The label of the edge from the witness to `j`. -/
  b : ℕ
  /-- For each extension, an earlier lemma and a copy of its network in the extension. -/
  by' : List (ℕ × List ℕ)

/-- The network of a lemma. -/
def RefLemma.net (l : RefLemma) : ℕ → ℕ → ℕ := fun x y => (l.code >>> (3 * (8 * x + y))) &&& 7

/-- Check that the network `E` on the points up to `n` contains the lemma at the position `ref.1`
of `known`, on the points listed in `ref.2`. -/
def checkCopy (known : List (ℕ × (ℕ → ℕ → ℕ))) (n : ℕ) (E : ℕ → ℕ → ℕ) (ref : ℕ × List ℕ) :
    Bool :=
  match known[ref.1]? with
  | none => false
  | some (m, M) =>
    (List.range m).all fun x => decide (ref.2.getD x 0 ≤ n) &&
      (List.range m).all fun y => M x y == E (ref.2.getD x 0) (ref.2.getD y 0)

/-- Check that each extension contains a known lemma. -/
def checkCopies (known : List (ℕ × (ℕ → ℕ → ℕ))) (n : ℕ) (N : ℕ → ℕ → ℕ) :
    List (List ℕ) → List (ℕ × List ℕ) → Bool
  | [], [] => true
  | lab :: labs, ref :: refs =>
    checkCopy known n (C.addPoint n N lab) ref && checkCopies known n N labs refs
  | _, _ => false

/-- Check a lemma, given the networks of the earlier lemmas. -/
def checkLemma (known : List (ℕ × (ℕ → ℕ → ℕ))) (l : RefLemma) : Bool :=
  decide (l.i < l.n) && decide (l.j < l.n) && decide (l.a < C.k) && decide (l.b < C.k) &&
    C.cyc l.a l.b (l.net l.i l.j) &&
    C.checkCopies known l.n l.net (C.partials l.net l.i l.j l.a l.b l.n) l.by'

/-- Check a list of lemmas, the last of which is the network on a single point. The networks of
the lemmas that are checked are kept in `known`, the most recent first. -/
def refuteLemmas : List (ℕ × (ℕ → ℕ → ℕ)) → List RefLemma → Bool
  | known, [] =>
    match known.head? with
    | some (n, N) => decide (n = 1) && decide (N 0 0 = 0)
    | none => false
  | known, l :: ls => C.checkLemma known l && refuteLemmas ((l.n, l.net) :: known) ls

private theorem exists_checkCopy {known : List (ℕ × (ℕ → ℕ → ℕ))} {n : ℕ} {N : ℕ → ℕ → ℕ} :
    ∀ (labs : List (List ℕ)) (refs : List (ℕ × List ℕ)),
      C.checkCopies known n N labs refs = true →
      ∀ lab ∈ labs, ∃ ref, checkCopy known n (C.addPoint n N lab) ref = true
  | [], _, _, _, h => by simp at h
  | _ :: _, [], h, _, _ => by simp [checkCopies] at h
  | lab :: labs, ref :: refs, h, lab', hlab' => by
    simp only [checkCopies, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hlab' with rfl | hlab'
    · exact ⟨ref, h.1⟩
    · exact exists_checkCopy labs refs h.2 lab' hlab'

private theorem not_embeds_of_checkCopy {X : Type*} (R : C.Rep X)
    {known : List (ℕ × (ℕ → ℕ → ℕ))} (hk : ∀ S ∈ known, ¬R.Embeds S.1 S.2) {n : ℕ}
    {E : ℕ → ℕ → ℕ} {ref : ℕ × List ℕ} (h : checkCopy known n E ref = true) :
    ¬R.Embeds (n + 1) E := by
  rintro ⟨p, hp⟩
  unfold checkCopy at h
  split at h
  · exact absurd h (by simp)
  · next m M hm =>
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    refine hk (m, M) (List.mem_of_getElem? hm) ⟨fun x => p (ref.2.getD x 0), fun x hx y hy => ?_⟩
    rw [hp _ (Nat.lt_succ_of_le (h x hx).1) _ (Nat.lt_succ_of_le (h y hy).1)]
    exact ((h x hx).2 y hy).symm

private theorem not_embeds_of_checkLemma (hC : C.Lawful) {X : Type*} (R : C.Rep X)
    {known : List (ℕ × (ℕ → ℕ → ℕ))} (hk : ∀ S ∈ known, ¬R.Embeds S.1 S.2) {l : RefLemma}
    (h : C.checkLemma known l = true) : ¬R.Embeds l.n l.net := by
  simp only [checkLemma, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hi, hj⟩, ha⟩, hb⟩, hab⟩, h⟩ := h
  intro hN
  obtain ⟨lab, hlab, hE⟩ := R.exists_embeds_addPoint hC hi hj ha hb hab hN
  obtain ⟨ref, href⟩ := exists_checkCopy _ _ h lab hlab
  exact not_embeds_of_checkCopy R hk href hE

private theorem not_rep_of_refuteLemmas_aux (hC : C.Lawful) {X : Type*} [Nonempty X]
    (R : C.Rep X) : ∀ (ls : List RefLemma) (known : List (ℕ × (ℕ → ℕ → ℕ))),
      (∀ S ∈ known, ¬R.Embeds S.1 S.2) → C.refuteLemmas known ls = true → False
  | [], known, hk, h => by
    unfold refuteLemmas at h
    split at h
    · next n N hlast =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨x⟩ := ‹Nonempty X›
      refine hk (n, N) (List.mem_of_mem_head? hlast) ⟨fun _ => x, fun a ha b hb => ?_⟩
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      exact (R.L_self x).trans h.2.symm
    · exact absurd h (by simp)
  | l :: ls, known, hk, h => by
    simp only [refuteLemmas, Bool.and_eq_true] at h
    refine not_rep_of_refuteLemmas_aux hC R ls _ (fun S hS => ?_) h.2
    rcases List.mem_cons.mp hS with rfl | hS
    · exact not_embeds_of_checkLemma hC R hk h.1
    · exact hk S hS

/-- A code with a refutation by lemmas has no network on a nonempty type. -/
theorem not_rep_of_refuteLemmas (hC : C.Lawful) {ls : List RefLemma}
    (h : C.refuteLemmas [] ls = true) {X : Type*} [Nonempty X] (R : C.Rep X) : False :=
  not_rep_of_refuteLemmas_aux hC R ls [] (by simp) h

end CycleCode

namespace IntegralAtom

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is not representable when there is a refutation, given as
the list of its steps, that passes `CycleCode.refute`. -/
theorem not_representable_of_refutation {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))]
    (prog : List CycleCode.RefStep) (h : (cycleCode g).refute prog = true) :
    ¬Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  intro hr
  obtain ⟨X, _, ⟨R⟩⟩ := (cycleCodeSound g).representable_iff.mp hr
  exact CycleCode.not_rep_of_refute (cycleCodeSound g).lawful h R

/-- The complex algebra of `ofCycles g` is not representable when there is a refutation, given as
a list of lemmas, that passes `CycleCode.refuteLemmas`. -/
theorem not_representable_of_lemmas {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))]
    (ls : List CycleCode.RefLemma) (h : (cycleCode g).refuteLemmas [] ls = true) :
    ¬Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  intro hr
  obtain ⟨X, _, ⟨R⟩⟩ := (cycleCodeSound g).representable_iff.mp hr
  exact CycleCode.not_rep_of_refuteLemmas (cycleCodeSound g).lawful h R

end IntegralAtom

end Cslib.RelationAlgebra
