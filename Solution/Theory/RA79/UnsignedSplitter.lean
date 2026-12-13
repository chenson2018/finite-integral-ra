/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.UnsignedPaint
public import Solution.Theory.RA79.UnsignedInvariant
public import Solution.Theory.RA79.Returns

/-! # A splitter preserving five tests and excluding three pairs of slots -/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
open EndColumn (atPoint paint read triangle)
variable {X : Type*} {M : code.Rep X} {a d : ℕ} {p q : Probe M}

private theorem readTests (a : ℕ) (p : Probe M) (W : Fin 5 → Probe M) :
    ∀ᶠ j in U X, ∀ i, paint a (atPoint M (p.val j)) (W i) = paint a p (W i) := by
  apply eventually_all.mpr
  intro i
  apply (labels p (W i)).mono
  intro j h
  obtain ⟨_,e,g⟩ := ((read (W i) (p.val j)).and h).exists
  exact congrArg (MissedTable.orient a 3) (e.symm.trans g)

private theorem atLabel (M : code.Rep X) (x y : X) :
    (atPoint M x).L (atPoint M y) = M.L x y := by
  obtain ⟨_,g⟩ := (labels (atPoint M x) (atPoint M y)).exists
  exact g.exists.choose_spec.symm

private theorem slotSample (k : Blue d) (r : Red a) [Finite (Index M d)]
    (s : Fin 5 ≃ Index M d) (p : Probe M) :
    ∀ᶠ j in U X, ∀ b, slotFor k r s (atPoint M (p.val j)) b = slotFor k r s p b := by
  apply ((aim_eq k r p).and (aim_eq k (rr r) p)).mono
  rintro j ⟨u,v⟩ b
  unfold slotFor
  rw [aimPoint,aimPoint,u,v]

private theorem slotNe (k : Blue d) (r : Red a) [Finite (Index M d)]
    (s : Fin 5 ≃ Index M d) (h : p.L q = a) (b c : Bool) (test : b = false ∨ c = true) :
    slotFor k r s p b ≠ slotFor k r s q c := by
  rcases test with rfl|rfl
  · cases c
    · exact s.symm.injective.ne (aimNe k r r h)
    exact s.symm.injective.ne (aimNe k r (rr r) h)
  cases b
  · exact s.symm.injective.ne (aimNe k r (rr r) h)
  exact s.symm.injective.ne (aimNeRev k r (rr r) h).symm

/-- Sample the first probe with both pairs of slots, then choose a distinct
point from the second probe. Both samples preserve all five test labels. -/
theorem splitter [Finite (Index M 3)] [Finite (Index M 4)] (r : Red a)
    (s : Fin 5 ≃ Index M 3) (t : Fin 5 ≃ Index M 4)
    (p q : Probe M) (f : Far q 4) (W : Fin 5 → Probe M) :
    ∃ z : Probe M, (∀ i, tri5 1 (paint a p (W i)) (paint a z (W i)) = true) ∧
      (∀ i, tri5 3 (paint a q (W i)) (paint a z (W i)) = true) ∧
      ∀ low b c : Bool, (b = false ∨ c = true) → slots r s t z low b ≠ slots r s t p low c := by
  obtain ⟨i,u,h,l⟩ := ((readTests a p W).and
    ((slotSample (.inl rfl) r s p).and (slotSample (.inr rfl) r t p))).exists
  obtain ⟨j,v,ne⟩ := ((readTests a q W).and (f.fresh (.inr rfl) (p.val i))).exists
  obtain ⟨z,xz,yz⟩ := bracket M (rr r) (.inr rfl) ne.symm
  have zx := (atLabel M z (p.val i)).trans ((rev (rr r) xz).trans (rd r))
  have zy : (atPoint M z).L (atPoint M (q.val j)) = 3 :=
    (atLabel M z (q.val j)).trans (flip M (.inr rfl) yz)
  refine ⟨atPoint M z,fun m ↦ ?_,fun m ↦ ?_,fun low b c test ↦ ?_⟩
  · have one : paint a (atPoint M z) (atPoint M (p.val i)) = 1 := by
      unfold paint
      rw [zx]
      rcases r with rfl|rfl <;> rfl
    rw [← u m,← one]
    exact triangle r _ _ _
  · have three : paint a (atPoint M z) (atPoint M (q.val j)) = 3 := by
      unfold paint
      rw [zy]
      rcases r with rfl|rfl <;> rfl
    rw [← v m,← three]
    exact triangle r _ _ _
  cases low
  · change slotFor (.inl rfl) r s _ b ≠ slotFor (.inl rfl) r s p c
    rw [← h c]
    exact slotNe (.inl rfl) r s zx b c test
  change slotFor (.inr rfl) r t _ b ≠ slotFor (.inr rfl) r t p c
  rw [← l c]
  exact slotNe (.inr rfl) r t zx b c test

end RACatalog.S0N2.RA79.UnsignedEnd
