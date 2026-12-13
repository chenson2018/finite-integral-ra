/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PairSamples

/-!
# Reading an infinite array from a coupled pair

All four entries comparing any earlier pair to any later pair are
prescribed by separate sampling. The two entries within one pair are
prescribed by the joint sample.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X Y : Type*} {M : code.Rep X} {P Q : Ultrafilter X} {a : ℕ}

private theorem sequence {D : Ultrafilter Y} {S : Y → Prop} {T : Y → Y → Prop}
    (s : ∀ᶠ u in D, S u) (t : ∀ᶠ u in D, ∀ᶠ v in D, T u v) :
    ∃ f : ℕ → Y, (∀ i, S (f i)) ∧ ∀ i j, i < j → T (f i) (f j) := by
  classical
  let Good := {u : Y // ∀ᶠ v in D, T u v}
  have pick (F : Finset Good) : ∃ u : Good, S u ∧ ∀ w ∈ F, T w u := by
    have h : ∀ᶠ v in D, ∀ w ∈ F, T w v :=
      (eventually_all_finset _).mpr fun w _ ↦ w.property
    obtain ⟨u,e,b,c⟩ := (t.and (s.and h)).exists
    exact ⟨⟨u,e⟩,b,c⟩
  choose next legal after using pick
  let F (n : ℕ) := Nat.rec (motive := fun _ ↦ Finset Good) ∅
    (fun _ f ↦ insert (next f) f) n
  have mono : Monotone F := monotone_nat_of_le_succ fun i ↦ Finset.subset_insert _ _
  exact ⟨fun i ↦ next (F i),fun i ↦ legal (F i),fun i j ij ↦
    after (F j) (next (F i)) (mono (show i+1 ≤ j from ij) (Finset.mem_insert_self _ _))⟩

theorem Joint.array (h : Joint M P Q a) :
    ∃ x y : ℕ → X, (∀ i, M.L (x i) (y i) = a) ∧
      ∀ i j, i < j →
        M.L (x i) (x j) = first M P P ∧ M.L (x i) (y j) = first M P Q ∧
        M.L (y i) (x j) = first M Q P ∧ M.L (y i) (y j) = first M Q Q := by
  obtain ⟨D,rfl,rfl,e⟩ := h
  have one (p q : X × X → X) :
      ∀ᶠ u in D, ∀ᶠ v in D, M.L (p u) (q v) = first M (D.map p) (D.map q) :=
    read M (D.map p) (D.map q)
  have t := (one Prod.fst Prod.fst).and ((one Prod.fst Prod.snd).and
    ((one Prod.snd Prod.fst).and (one Prod.snd Prod.snd)))
  obtain ⟨f,i,j⟩ := sequence e (t.mono fun _ x ↦
    x.1.and (x.2.1.and (x.2.2.1.and x.2.2.2)))
  exact ⟨fun k ↦ (f k).1,fun k ↦ (f k).2,i,j⟩

/-- A coupled blue label that occurs in neither sampling order gives
the identity matrix as a submatrix of the forward blue relation. -/
theorem Joint.clique (h : Joint M P Q 3)
    (f : first M P Q ≠ 3) (g : first M Q P ≠ 4) : BlueClique M := by
  obtain ⟨x,y,d,t⟩ := h.array
  refine ⟨x,y,fun i j ↦ ⟨fun a ↦ ?_,fun e ↦ e ▸ d i⟩⟩
  rcases lt_trichotomy i j with l | l | l
  · exact (f ((t i j l).2.1.symm.trans a)).elim
  · exact l
  · exact (g ((t j i l).2.2.1.symm.trans (flip M (.inl rfl) a))).elim

/-- Equivalently, without the infinite array each coupled blue label
must occur in one of the two sampling orders. -/
theorem strict (no : ¬ BlueClique M) (h : Joint M P Q a) (k : Blue a) :
    first M P Q = a ∨ first M Q P = 7 - a := by
  rcases k with rfl|rfl
  · exact or_iff_not_imp_left.mpr fun f ↦ by_contra fun g ↦ no (h.clique f g)
  · have t : Joint M Q P 3 := h.reverse
    exact or_iff_not_imp_right.mpr fun f ↦ by_contra fun g ↦ no (t.clique f g)

end RACatalog.S0N2.RA79.PairSamples
