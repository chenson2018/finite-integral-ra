/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MixedSamples

/-!
# Simultaneous refinement of ordered comparisons

Interleave countably many rows. For each two rows, sufficiently
late samples have exactly the prescribed comparisons in time order.
On a countable base the refined columns agree on every ordinary
point. The statement does not preserve arbitrary joint contacts.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X}

theorem interleave (M : code.Rep X) (P : ℕ → Ultrafilter X)
    (A : ℕ → ℕ → X → Prop) (mem : ∀ i n, ∀ᶠ x in P i, A i n x) :
    ∃ x : ℕ → ℕ → X, (∀ i n, ∀ k ≤ n, A i k (x i n)) ∧
      ∀ i j n m, j ≤ n → Nat.pair i n < Nat.pair j m →
        M.L (x i n) (x j m) = first M (P i) (P j) := by
  classical
  let row (n : ℕ) := n.unpair.1
  let good (n : ℕ) (x : X) := (∀ k ∈ Finset.range (n+1), A (row n) k x) ∧
    ∀ j ∈ Finset.range (n+1), ∀ᶠ y in P j, M.L x y = first M (P (row n)) (P j)
  have ok (n) : ∀ᶠ x in P (row n), good n x :=
    ((eventually_all_finset _).mpr fun k _ ↦ mem _ k).and
      ((eventually_all_finset _).mpr fun j _ ↦ read M _ (P j))
  let rel (m n : ℕ) (x y : X) := row n ≤ m →
    M.L x y = first M (P (row m)) (P (row n))
  have more (n : ℕ) (f : ∀ m, m < n → {x // good m x}) :
      ∃ y : {x // good n x}, ∀ m h, rel m n (f m h).val y.val := by
    have earlier : ∀ᶠ y in P (row n), ∀ m : Fin n, rel m n (f m m.isLt).val y := by
      apply eventually_all.mpr
      intro m
      by_cases h : row n ≤ m.val
      · exact ((f m m.isLt).property.2 _ (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).mono
          fun _ t _ ↦ t
      exact Eventually.of_forall fun _ u ↦ (h u).elim
    obtain ⟨y,a,b⟩ := ((ok n).and earlier).exists
    exact ⟨⟨y,a⟩,fun m h ↦ b ⟨m,h⟩⟩
  let next := fun n f ↦ (more n f).choose
  let seq := Nat.lt_wfRel.wf.fix next
  have eq (n) : seq n = next n (fun m _ ↦ seq m) := WellFounded.fix_eq _ _ _
  refine ⟨fun i n ↦ (seq (Nat.pair i n)).val,fun i n k le ↦ ?_,fun i j n m le lt ↦ ?_⟩
  · have t := (seq (Nat.pair i n)).property.1 k
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (le.trans (Nat.right_le_pair i n))))
    simpa [row] using t
  have t : rel (Nat.pair i n) (Nat.pair j m)
      (seq (Nat.pair i n)).val (seq (Nat.pair j m)).val := by
    rw [eq (Nat.pair j m)]
    exact (more (Nat.pair j m) (fun z _ ↦ seq z)).choose_spec _ lt
  have h : row (Nat.pair j m) ≤ Nat.pair i n := by
    simpa [row] using le.trans (Nat.right_le_pair i n)
  simpa [row] using t h


/-- The new probes can be chosen in prescribed neighbourhoods, even
countable intersections. Every label on a rectangle between distinct
indices is one of the two ordered labels read in the same direction. -/
theorem refineProbes [Nonempty X] [Countable X] (M : code.Rep X)
    (P : ℕ → Ultrafilter X) (A : ℕ → ℕ → X → Prop)
    (mem : ∀ i n, ∀ᶠ x in P i, A i n x) :
    ∃ Q : ℕ → Ultrafilter X,
      (∀ i n, ∀ᶠ x in Q i, A i n x) ∧
      (∀ i (x : X) d, (∀ᶠ y in Q i, M.L x y = d) ↔ ∀ᶠ y in P i, M.L x y = d) ∧
      (∀ i j, first M (Q i) (Q j) = first M (P i) (P j)) ∧
      ∀ i j, i ≠ j → ∀ᶠ p in (Q i : Filter X) ×ˢ (Q j : Filter X),
        M.L p.1 p.2 = first M (P i) (P j) ∨
        M.L p.1 p.2 = code.conv (first M (P j) (P i)) := by
  classical
  obtain ⟨u,onto⟩ := exists_surjective_nat X
  let B (i n : ℕ) (x : X) := A i n x ∧
    M.L (u n) x = first M (pure (u n)) (P i) ∧
    ∀ᶠ y in P n, M.L x y = first M (P i) (P n)
  have hB (i n) : ∀ᶠ x in P i, B i n x := by
    have t : ∀ᶠ x in P i, M.L (u n) x = first M (pure (u n)) (P i) :=
      read M (pure (u n)) (P i)
    exact (mem i n).and (t.and (read M (P i) (P n)))
  obtain ⟨x,test,order⟩ := interleave M P B hB
  let V := Ultrafilter.of (atTop : Filter ℕ)
  let Q (i : ℕ) := V.map (x i)
  have big (n : ℕ) : ∀ᶠ m in V, n ≤ m :=
    (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)
  have good (i n) : ∀ᶠ z in Q i, B i n z :=
    show ∀ᶠ m in V, B i n (x i m) from (big n).mono fun m e ↦ test i m n e
  have same (i : ℕ) (z : X) (d : ℕ) :
      (∀ᶠ y in Q i, M.L z y = d) ↔ ∀ᶠ y in P i, M.L z y = d := by
    obtain ⟨n,rfl⟩ := onto z
    have a := (good i n).mono fun _ t ↦ t.2.1
    have b := (hB i n).mono fun _ t ↦ t.2.1
    constructor
    · intro c
      obtain ⟨_,g,h⟩ := (a.and c).exists
      rwa [← g.symm.trans h]
    intro c
    obtain ⟨_,g,h⟩ := (b.and c).exists
    rwa [← g.symm.trans h]
  refine ⟨Q,fun i n ↦ (good i n).mono fun _ t ↦ t.1,same,fun i j ↦ ?_,fun i j ne ↦ ?_⟩
  · obtain ⟨z,a,b⟩ := ((good i j).and (read M (Q i) (Q j))).exists
    obtain ⟨_,g,h⟩ := (((same j z _).mp b).and a.2.2).exists
    exact g.symm.trans h
  have tail (i j) : ∀ᶠ z in Q i, ∃ n, j ≤ n ∧ z = x i n :=
    show ∀ᶠ m in V, ∃ n, j ≤ n ∧ x i m = x i n from
      (big j).mono fun m h ↦ ⟨m,h,rfl⟩
  apply ((tail i j).prod_mk (tail j i)).mono
  rintro ⟨_,_⟩ ⟨⟨n,h,rfl⟩,m,g,rfl⟩
  rcases lt_trichotomy (Nat.pair i n) (Nat.pair j m) with lt|eq|gt
  · exact .inl (order i j n m h lt)
  · exact (ne (Nat.pair_eq_pair.mp eq).1).elim
  · exact .inr ((M.L_conv sound.lawful (x j m) (x i n)).trans
      (congrArg _ (order j i m n g gt)))

end RACatalog.S0N2.RA79.PairSamples
