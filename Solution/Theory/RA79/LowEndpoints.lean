/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.DenseFour
public import Solution.Theory.RA79.IncomingCapacity
public import Solution.Theory.RA79.UnsignedTargets

/-! # The low endpoints of each high edge -/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal Filter Finset
variable {X : Type*} {M : code.Rep X} {b : ℕ}

section
variable [DecidableEq (Index M b)] (k : Blue b)

noncomputable def ends (M : code.Rep X) [DecidableEq (Index M b)] (x : X) :=
  ({target (M := M) k (.inl rfl) x,target (M := M) k (.inr rfl) x} : Finset (Index M b))

theorem memEnds (no : ¬ FixedAnchor M b) {x : X} {i : Index M b} :
    i ∈ ends k M x ↔ i.val x := by
  simp only [ends,mem_insert,mem_singleton]
  constructor
  · rintro (rfl|rfl) <;> exact targetMem _ _ _
  intro h
  have eq {d : ℕ} (r : Red d) (e : (EndColumn.atPoint M x).L (pick i) = d) :
      i = target (M := M) k r x := by
    obtain ⟨p,g,u,v⟩ := targetRealized (M := M) k r x
    exact Subtype.ext ((picked i).symm.trans ((fixedUnique k no (far i) g x r e v).trans u))
  rcases redAtIndex h with e|e
  · exact .inl (eq (.inl rfl) e)
  exact .inr (eq (.inr rfl) e)

end

variable [Fintype (Index M (7 - b))] [DecidableEq (Index M (7 - b))]
  (k : Blue b)

noncomputable def endpoints (M : code.Rep X) [Fintype (Index M (7 - b))]
    [DecidableEq (Index M (7 - b))] (i : Index M b) : Finset (Index M (7 - b)) :=
  {aim (br k) (.inl rfl) (pick i),aim (br k) (.inr rfl) (pick i)}

theorem endpointSize (i : Index M b) :
    (endpoints k M i).Nonempty ∧ (endpoints k M i).card ≤ 2 :=
  ⟨⟨_,mem_insert_self _ _⟩,card_le_two⟩

theorem endpointTest (i : Index M b) :
    ∀ᶠ r in U X, ends (br k) M ((pick i).val r) = endpoints k M i := by
  apply ((aim_eq (br k) (.inl rfl) (pick i)).and (aim_eq (br k) (.inr rfl) (pick i))).mono
  intro r h
  rw [ends,endpoints,h.1,h.2]

theorem linked (low : ¬ FixedAnchor M (7 - b)) {i : Index M b} {j : Index M (7 - b)}
    (m : j ∈ endpoints k M i) : Hits i j := by
  apply (endpointTest k i).mono
  intro r e
  exact (memEnds _ low).mp (e.symm ▸ m)

theorem endpointDegree [Nonempty X] [Fintype (Index M b)]
    (no : ¬ FixedAnchor M b) (low : ¬ FixedAnchor M (7 - b)) (j : Index M (7 - b)) :
    (∑ i, incidence (endpoints k M) i j) ≤ 4 := by
  let A := endpoints k M
  let R := univ.filter fun i ↦ j ∈ A i
  let D := R.attach.filter fun i ↦ A i.val = {j}
  have hit (i : ↥R) := linked k low (i := i.val) (j := j) (mem_filter.mp i.property).2
  have bound : Fintype.card (↥R) + D.card ≤ 4 := by
    apply incomingCapacity k no (f := Subtype.val) Subtype.val_injective hit D
    intro a m
    apply (endpointTest k a.val).mono
    intro r e y t
    have eq := e.trans (show endpoints k M a.val = {j} from (mem_filter.mp m).2)
    have same {d : ℕ} (red : Red d) :
        target (M := M) (br k) red ((pick a.val).val r) = j := by
      apply mem_singleton.mp
      rw [← eq]
      rcases red with u|u <;> subst d <;> simp [ends]
    rcases t with u|u
    · rw [← same (.inl rfl)]
      exact miss _ _ u
    rw [← same (.inr rfl)]
    exact miss _ _ u
  change (∑ i, incidence A i j) ≤ 4
  have eq : R.filter (fun i ↦ A i = {j}) = univ.filter (fun i ↦ A i = {j}) := by
    ext i
    simp [R]
    grind
  rw [Fintype.card_coe] at bound
  unfold D at bound
  rw [filter_attach (fun i ↦ A i = {j}) R,card_map,card_attach,eq] at bound
  simpa only [incidence,sum_add_distrib,sum_boole,Nat.cast_id] using bound

end RACatalog.S0N2.RA79.UnsignedEnd
