/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SilentPairs

/-!
# Extracting ordinary chains from comparisons at opposite ends

The diagonal can use an independently chosen joint label at every
stage. All other labels use the two ordered comparisons. One can
prescribe fresh finite tests separately at every stage.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {H L : Ultrafilter X}

theorem Joint.chains (hi : AtEnd M b H) (lo : AtEnd M (7 - b) L)
    {c : ℕ → ℕ} (joint : ∀ i, Joint M H L (c i)) (F : ℕ → Finset X) :
    ∃ x y : ℕ → X,
      (∀ i, Extreme M (F i) b (x i) ∧ Extreme M (F i) (7 - b) (y i) ∧ M.L (x i) (y i) = c i) ∧
      ∀ i j, i < j → M.L (x i) (x j) = b ∧ M.L (y i) (y j) = 7 - b ∧
        M.L (x i) (y j) = first M H L ∧ M.L (y i) (x j) = first M L H := by
  classical
  let good (p : X × X) :=
    (∀ᶠ z in H, M.L p.1 z = b ∧ M.L p.2 z = first M L H) ∧
    (∀ᶠ z in L, M.L p.2 z = 7 - b ∧ M.L p.1 z = first M H L)
  let rel (p q : X × X) :=
    M.L p.1 q.1 = b ∧ M.L p.2 q.2 = 7 - b ∧
    M.L p.1 q.2 = first M H L ∧ M.L p.2 q.1 = first M L H
  have hh := read M H H
  have ll := read M L L
  rw [(hi.colour H).resolve_left (noSelf M H)] at hh
  rw [(lo.colour L).resolve_left (noSelf M L)] at ll
  have more (n : ℕ) (f : ∀ i, i < n → {p // good p}) :
      ∃ q : {p // good p}, (Extreme M (F n) b q.val.1 ∧ Extreme M (F n) (7 - b) q.val.2 ∧
        M.L q.val.1 q.val.2 = c n) ∧ ∀ i h, rel (f i h).val q.val := by
    obtain ⟨D,dh,dl,e⟩ := joint n
    have ph {u : X → Prop} (t : ∀ᶠ z in H, u z) : ∀ᶠ p : X × X in D, u p.1 :=
      pull (p := Prod.fst) (by rw [dh]; exact t)
    have pl {u : X → Prop} (t : ∀ᶠ z in L, u z) : ∀ᶠ p : X × X in D, u p.2 :=
      pull (p := Prod.snd) (by rw [dl]; exact t)
    have g : ∀ᶠ q in D, good q :=
      ((ph (hh.and (read M H L))).and (pl (ll.and (read M L H)))).mono
        fun _ t ↦ ⟨t.1.1.and t.2.2,t.2.1.and t.1.2⟩
    have prior : ∀ᶠ q in D, ∀ i : Fin n, rel (f i i.isLt).val q := by
      apply eventually_all.mpr
      intro i
      have a := (f i i.isLt).property
      exact ((ph a.1).and (pl a.2)).mono fun _ t ↦ ⟨t.1.1,t.2.1,t.2.2,t.1.2⟩
    obtain ⟨q,u,v,w,z,t⟩ := (g.and ((ph (hi (F n))).and ((pl (lo (F n))).and
      (e.and prior)))).exists
    exact ⟨⟨q,u⟩,⟨v,w,z⟩,fun i h ↦ t ⟨i,h⟩⟩
  let next := fun n f ↦ (more n f).choose
  let seq := Nat.lt_wfRel.wf.fix next
  have eq (n) : seq n = next n (fun i _ ↦ seq i) := WellFounded.fix_eq _ _ _
  refine ⟨fun i ↦ (seq i).val.1,fun i ↦ (seq i).val.2,fun i ↦ ?_,fun i j h ↦ ?_⟩
  · dsimp only
    rw [eq i]
    exact (more i (fun k _ ↦ seq k)).choose_spec.1
  dsimp only
  rw [eq j]
  exact (more j (fun k _ ↦ seq k)).choose_spec.2 i h


/-- In particular the ordinary cross labels are fixed on and above the
diagonal and fixed below it. When the ordered signs are opposite this
is a rectangle of a single sign. For equal signs the direction switches. -/
theorem crossChains (hi : AtEnd M b H) (lo : AtEnd M (7 - b) L)
    (r : Red (first M H L)) (s : Red (first M L H)) (F : ℕ → Finset X) :
    ∃ x y : ℕ → X,
      (∀ i, Extreme M (F i) b (x i) ∧ Extreme M (F i) (7 - b) (y i)) ∧
      (∀ i j, i < j → M.L (x i) (x j) = b ∧ M.L (y i) (y j) = 7 - b) ∧
      ∀ i j, Red (M.L (x i) (y j)) ∧
        M.L (x i) (y j) = if i ≤ j then first M H L else 3 - first M L H := by
  obtain ⟨x,y,g,t⟩ := Joint.chains hi lo (c := fun _ ↦ first M H L)
    (fun _ ↦ separate M H L) F
  refine ⟨x,y,fun i ↦ ⟨(g i).1,(g i).2.1⟩,
    fun i j h ↦ ⟨(t i j h).1,(t i j h).2.1⟩,fun i j ↦ ?_⟩
  split
  next h =>
    have u : M.L (x i) (y j) = first M H L := by
      rcases h.eq_or_lt with e|v
      · subst j
        exact (g i).2.2
      exact (t i j v).2.2.1
    exact ⟨u.symm ▸ r,u⟩
  next h =>
    have u := rev s (t j i (lt_of_not_ge h)).2.2.2
    exact ⟨u.symm ▸ rr s,u⟩

end RACatalog.S0N2.RA79.PairSamples
