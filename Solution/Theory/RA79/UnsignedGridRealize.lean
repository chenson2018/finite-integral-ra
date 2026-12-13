/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.UnsignedSplitter
public import Solution.Theory.RA79.UnsignedGrid

/-! # Realizing the five return tests with variable signed representatives -/


@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
namespace UnsignedEnd
noncomputable section
variable {X : Type*} {M : code.Rep X} {a b c d : ℕ} {p q : Probe M}

open Domain
open EndColumn (paint triangle values colLabels atPoint)

private theorem fixedMiss (k : Blue b) (n : ¬ Interleaving M b) [Finite (Index M b)]
    (l : Blue c) (m : ¬ Interleaving M c) [Finite (Index M c)]
    (i : Index M b) (f : Far p b) (e : p.support = i.val) (g : Far q c)
    (u : ¬ Red ((pick i).L q)) : ¬ Red (p.L q) := by
  rw [red_iff l m g,aimInvariant k n l m (.inl rfl) f i e,aimInvariant k n l m (.inr rfl) f i e,
    ← red_iff l m g]
  exact u

/-- If the class at j misses both endpoints, every representative of
that class sees the return in red. Realize the sign of the specified
target at an ordinary sample. The resulting red triangle cannot have
two equal signs from that point. -/
private theorem forceSign (k : Blue b) (n : ¬ Interleaving M b) [Finite (Index M b)]
    (h : ¬ Interleaving M 3) (l : ¬ Interleaving M 4)
    [Finite (Index M 3)] [Finite (Index M 4)]
    (r : Red a) (s : Red d) (i : Index M b) (u v w : Probe M) (high : Far u 3) (low : Far v 4)
    (before : ∀ p, tri5 (paint a p u) 3 (paint a p w) = true)
    (after : ∀ p, tri5 (paint a p w) 3 (paint a p v) = true)
    (nz : ∀ p, paint a p w ≠ 0)
    (hit : aim k s p = i) (left : paint a (pick i) u = 3)
    (right : paint a (pick i) v = 4) : paint a p w ≠ MissedTable.orient a 3 d := by
  intro eq
  obtain ⟨x,t,test,f,e,sign⟩ := sample k s i hit
    (P := fun x ↦ (atPoint M x).L w = p.L w) (colLabels p w)
  have m₁ : ¬ Red ((pick i).L u) := by
    rw [← paintedRed r,left]
    decide
  have m₂ : ¬ Red ((pick i).L v) := by
    rw [← paintedRed r,right]
    decide
  have b₁ := (values high t).resolve_left (fixedMiss k n (.inl rfl) h i f e high m₁)
  have b₂ := (values low t).resolve_left (fixedMiss k n (.inr rfl) l i f e low m₂)
  have L := before t
  have R := after t
  rw [show paint a t u = 3 from by unfold paint; rw [b₁]; rcases r with rfl|rfl <;> rfl] at L
  rw [show paint a t v = 4 from by unfold paint; rw [b₂]; rcases r with rfl|rfl <;> rfl] at R
  have T := triangle r (atPoint M x) t w
  rw [show paint a (atPoint M x) t = _ from congrArg (MissedTable.orient a 3) sign,
    show paint a (atPoint M x) w = _ from (congrArg (MissedTable.orient a 3) test).trans eq] at T
  have law : ∀ y : Fin 5, y ≠ 0 → tri5 3 3 y = true → tri5 y 3 4 = true →
      tri5 (MissedTable.orient a 3 d) y (MissedTable.orient a 3 d) ≠ true := by
    rcases r with rfl|rfl <;> rcases s with rfl|rfl <;> decide +kernel
  exact law _ (nz t) L R T

private theorem slotEdge (k : Blue b) (n : ¬ Interleaving M b) [Finite (Index M b)]
    (l : Blue c) (m : ¬ Interleaving M c) [Finite (Index M c)]
    (r : Red a) (s : Fin 5 ≃ Index M b) (t : Fin 5 ≃ Index M c)
    (p : Probe M) (neg : Bool) (j : Fin 5) (x y : Bool) (ok : x = neg ∨ y ≠ neg)
    (e : slotFor k r s p neg = j) :
    slotFor l r t p x ≠ slotFor l r t (pick (s j)) y := by
  cases neg <;> cases x <;> cases y <;>
    simp only [slotFor, Bool.false_eq_true, ↓reduceIte] at e ⊢ <;>
    first | (exfalso; revert ok; decide) | apply t.symm.injective.ne
  · exact (virtualEdge k n r _ (s.symm_apply_eq.mp e) l m r).1
  · exact (virtualEdge k n r _ (s.symm_apply_eq.mp e) l m (rr r)).1
  · exact (virtualEdge k n r _ (s.symm_apply_eq.mp e) l m (rr r)).2.symm
  · have v := (virtualEdge k n (rr r) _ (s.symm_apply_eq.mp e) l m r).2.symm
    rcases r with rfl|rfl <;> exact v
  · exact (virtualEdge k n (rr r) _ (s.symm_apply_eq.mp e) l m r).1
  · exact (virtualEdge k n (rr r) _ (s.symm_apply_eq.mp e) l m (rr r)).1

private theorem slotInj (k : Blue b) (n : ¬ Interleaving M b) (l : Blue c)
    [Finite (Index M c)] (r : Red a) (s : Fin 5 ≃ Index M b) (t : Fin 5 ≃ Index M c)
    (i j : Fin 5) (d : Bool) (e : i ≠ j) :
    slotFor l r t (pick (s i)) d ≠ slotFor l r t (pick (s j)) d := by
  cases d
  · exact t.symm.injective.ne ((injects k n l r).ne (s.injective.ne e))
  exact t.symm.injective.ne ((injects k n l (rr r)).ne (s.injective.ne e))

theorem realize (h : ¬ Interleaving M 3) (l : ¬ Interleaving M 4)
    [Finite (Index M 3)] [Finite (Index M 4)]
    (r : Red a) (s : Fin 5 ≃ Index M 3) (t : Fin 5 ≃ Index M 4)
    (one : ∀ i, aim (.inl rfl) r (pick (s i)) = s (i + 1))
    (two : ∀ i, aim (.inl rfl) (rr r) (pick (s i)) = s (i + 2))
    (three : ∀ i, aim (.inl rfl) r (pick (t i)) = s i) :
    ∃ g : Grid (Probe M), (∀ i, g.P false i = pick (s i)) ∧
      (∀ i, g.P true i = pick (t i)) ∧ g.slot = slots r s t := by
  let P (e : Bool) i := if e then pick (t i) else pick (s i)
  have edge (i : Fin 5) : Red ((pick (t i)).L (pick (s i))) :=
    redOfAim (.inl rfl) r ((congrArg Subtype.val (three i)).trans (picked _).symm)
  choose W nz before after using fun i ↦
    EndColumn.returnProbe r _ _ (far (s i)) (far (t i)) (.inr (edge i))
  obtain ⟨z,red,blue,avoid⟩ := splitter r s t (pick (s 0)) (pick (t 1)) (far _) W
  have nonzero : ∀ y : Fin 5, y ≠ 0 → holds 30 y := by decide +kernel
  refine ⟨⟨P,W,z,paint a,slots r s t,?_,?_,?_,fun i ↦ s.symm_apply_eq.mpr (one i),
    fun i ↦ s.symm_apply_eq.mpr (two i),fun i ↦ s.symm_apply_eq.mpr (three i),
    ?_,?_,?_,triangle r,fun i p ↦ nonzero _ (nz i p),before,after,?_,red,blue,avoid⟩,
    fun _ ↦ rfl,fun _ ↦ rfl,rfl⟩
  · intro p j
    change holds 14 (paint a p (pick (s j)))
    rcases values (far (s j)) p with e|e
    · exact widen 14 ((paintedRed r _ _).mpr e) (by decide +kernel)
    unfold paint
    rw [e]
    rcases r with rfl|rfl <;> decide +kernel
  · intro p j
    change holds 22 (paint a p (pick (t j)))
    rcases values (far (t j)) p with e|e
    · exact widen 22 ((paintedRed r _ _).mpr e) (by decide +kernel)
    unfold paint
    rw [e]
    rcases r with rfl|rfl <;> decide +kernel
  · intro p e d j
    cases e
    · have u := marked (.inl rfl) h r s p d j
      exact ⟨u.1,u.2.1⟩
    have u := marked (.inr rfl) l r t p d j
    exact ⟨u.1,u.2.1⟩
  · intro i j ne
    rw [paintedRed r,paintedRed r]
    exact covers (.inr rfl) l (t.injective.ne ne)
  · intro e i j k d ne
    cases e <;> cases k
    · exact slotInj (.inl rfl) h (.inl rfl) r s s i j d ne
    · exact slotInj (.inl rfl) h (.inr rfl) r s t i j d ne
    · exact slotInj (.inr rfl) l (.inl rfl) r t s i j d ne
    exact slotInj (.inr rfl) l (.inr rfl) r t t i j d ne
  · intro p e d j k b c ok
    cases e <;> cases k
    · exact slotEdge (.inl rfl) h (.inl rfl) h r s s p d j b c ok
    · exact slotEdge (.inl rfl) h (.inr rfl) l r s t p d j b c ok
    · exact slotEdge (.inr rfl) l (.inl rfl) h r t s p d j b c ok
    exact slotEdge (.inr rfl) l (.inr rfl) l r t t p d j b c ok
  intro p e d j i
  have test {b : ℕ} (k : Blue b) (n : ¬ Interleaving M b) [Finite (Index M b)]
      (u : Fin 5 ≃ Index M b) (hit : slotFor k r u p d = j)
      (x : paint a (pick (u j)) (pick (s i)) = 3)
      (y : paint a (pick (u j)) (pick (t i)) = 4) :
      paint a p (W i) ≠ (if d then 2 else 1) := by
    cases d
    · have g := forceSign k n h l r r (u j) _ _ (W i) (far (s i)) (far (t i))
        (before i) (after i) (nz i) (u.symm_apply_eq.mp hit) x y
      rcases r with rfl|rfl <;> exact g
    have g := forceSign k n h l r (rr r) (u j) _ _ (W i) (far (s i)) (far (t i))
      (before i) (after i) (nz i) (u.symm_apply_eq.mp hit) x y
    rcases r with rfl|rfl <;> exact g
  cases e
  · exact test (.inl rfl) h s
  exact test (.inr rfl) l t

end
end UnsignedEnd
end RACatalog.S0N2.RA79
