/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.RootSwitch
public import Solution.Theory.RA79.OrderedRoot

/-! # Mixed rooted half-graphs force infinitely many gaps -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion IntervalContacts IntervalEdge

variable {X : Type*} {M : code.Rep X} {p : X} {x y : ℕ → X} {a b c d : ℕ}

theorem OrderedRoot.avoidGaps (o : OrderedRoot M p x y a b c d) (f : (Gaps M p).Finite) :
    ∃ N : ℕ, ∀ i > N, x i ∉ Gaps M p ∧ y i ∉ Gaps M p := by
  have ix := chainInjective M (x := x) ⟨c,o.first,fun i j h ↦ (o.chains i j h).1⟩
  have iy := chainInjective M (x := y) ⟨d,o.second,fun i j h ↦ (o.chains i j h).2⟩
  obtain ⟨N,h⟩ := ((f.preimage ix.injOn).union (f.preimage iy.injOn)).bddAbove
  exact ⟨N,fun i hi ↦ ⟨fun m ↦ hi.not_ge (h (.inl m)),fun m ↦ hi.not_ge (h (.inr m))⟩⟩

/-- At a red diagonal, blue contacts in the same direction on both sides
force a gap strictly between the second endpoint and its contact. -/
private theorem betweenGap {u v s t : X} (r : Red a) (k : Blue b)
    (i : M.L p u = a) (j : M.L p v = 3 - a) (e : Red (M.L u v))
    (m : M.L p s = a) (n : M.L p t = 3 - a)
    (us : M.L u s = b) (sv : M.L s v = b) (vt : M.L v t = b) (ut : M.L u t = b)
    (fu : u ∉ Gaps M p) (fv : v ∉ Gaps M p) :
    ∃ z ∈ Gaps M p, M.L p z = 3 - a ∧ M.L v z = b ∧ M.L z t = b := by
  have i' := i.trans (rd r).symm
  obtain ⟨z,l,uz⟩ := bracket M (rr r) (br k) (oppositeOutside (rr r) i').1
  have zu := (flip M (br k) uz).trans (bd k)
  have vz := forcedAt (convexOfNotMem (rr r) i' fu) (rr r) k i' j e
    ⟨t,n,vt,fun h ↦ rb h k ut⟩ l (fun h ↦ rb h (br k) uz)
  refine ⟨z,?_,l,vz,step M k zu ut (comparable M (rr r) l n)⟩
  by_contra fz
  have zv := switchAt (convexOfNotMem r j fv) (convexOfNotMem r l fz) r k j i
    (reverseRed M e) ⟨s,m,us,fun h ↦ rb (reverseRed M h) k sv⟩ l zu
  rw [flip M k vz] at zv
  unfold Blue at k
  omega

/-- Take alternate intervals so their separating endpoints are strictly ordered. -/
private theorem manyGaps (r : Red a) (k : Blue b) (u : ℕ → X)
    (side : ∀ i, M.L p (u i) = a) (chain : ∀ i j, i < j → M.L (u j) (u i) = b)
    (gap : ∀ i, ∃ z ∈ Gaps M p, M.L p z = a ∧ M.L (u (i + 1)) z = b ∧ M.L z (u i) = b) :
    (Gaps M p).Infinite := by
  choose z mem hz using gap
  have inj : Function.Injective (fun i : ℕ ↦ z (2 * i)) := by
    have sep (i j : ℕ) (lt : i < j) : z (2 * i) ≠ z (2 * j) := by
      intro eq
      have l := step M k (hz (2 * j)).2.2 (chain (2 * i + 1) (2 * j) (by omega))
        (comparable M r (hz (2 * j)).1 (side _))
      rw [← eq,flip M k (hz (2 * i)).2.1] at l
      unfold Blue at k
      omega
    intro i j h
    exact le_antisymm (le_of_not_gt fun l ↦ sep j i l h.symm) (le_of_not_gt fun l ↦ sep i j l h)
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  exact mem _

/-- With opposite internal directions there are infinitely many exceptional
red neighbours of the root, all witnessed within the given representation. -/
theorem OrderedRoot.mixedGaps (o : OrderedRoot M p x y a b c d) (ne : c ≠ d) :
    (Gaps M p).Infinite := by
  intro f
  obtain ⟨N,h⟩ := o.avoidGaps f
  have r := o.red
  have k := o.blue
  have l := o.first
  have m := o.second
  have Xp (i) := (o.anchor i).1
  have Yp (i) := rev r (o.anchor i).2
  have diag (i) : Red (M.L (x i) (y i)) := (o.early i i le_rfl).symm ▸ r
  by_cases eq : c = b
  · subst c
    have db : d = 7 - b := by unfold Blue at *; omega
    refine manyGaps (rr r) k (fun i ↦ y (N + i)) (fun _ ↦ Yp _) ?_ ?_ f
    · intro i j ij
      exact (flip M (br k) ((o.chains (N + i) (N + j) (by omega)).2.trans db)).trans (bd k)
    intro i
    let j := N + i + 1
    exact betweenGap r k (Xp j) (Yp j) (diag j) (Xp (j + 1)) (Yp (N + i))
      (o.chains j (j + 1) (by omega)).1 (o.late (j + 1) j (by omega))
      ((flip M (br k) ((o.chains (N + i) j (by unfold j; omega)).2.trans db)).trans (bd k))
      (o.late j (N + i) (by unfold j; omega)) (h j (by unfold j; omega)).1
      (h j (by unfold j; omega)).2
  have cb : c = 7 - b := by unfold Blue at *; omega
  have db : d = b := by unfold Blue at *; omega
  have xp (i) := (Xp i).trans (rd r).symm
  refine manyGaps (rr (rr r)) k (fun i ↦ x (N + 1 + i)) (fun _ ↦ xp _) ?_ ?_ f
  · intro i j ij
    exact (flip M (br k) ((o.chains (N + 1 + i) (N + 1 + j) (by omega)).1.trans cb)).trans (bd k)
  intro i
  let j := N + 1 + i
  obtain ⟨z,g,e,u,v⟩ := betweenGap (rr r) (br k) (Yp j) (xp j) (reverseRed M (diag j))
    (Yp (N + i)) (xp (j + 1))
    (flip M k ((o.chains (N + i) j (by unfold j; omega)).2.trans db))
    (flip M k (o.late j (N + i) (by unfold j; omega)))
    ((o.chains j (j + 1) (by omega)).1.trans cb) (flip M k (o.late (j + 1) j (by omega)))
    (h j (by unfold j; omega)).2 (h j (by unfold j; omega)).1
  exact ⟨z,g,e,(flip M (br k) v).trans (bd k),(flip M (br k) u).trans (bd k)⟩

end RACatalog.S0N2.RA79
