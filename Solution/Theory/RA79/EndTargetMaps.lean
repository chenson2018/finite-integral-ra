/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndCard

/-! # The two signed targets of each column are permutations -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
namespace EndColumn
noncomputable section
variable {X : Type*} {M : code.Rep X} {a b : ℕ}

variable {c d : ℕ}

theorem distinct {s t u : Probe M} (h : Red (s.L t)) (r : Red d)
    (a : s.L u = d) (b : t.L u = d) : False := by
  obtain ⟨e,f⟩ := cycle h (a.symm ▸ r) (b.symm ▸ r)
  unfold Red at h
  omega

/-- Each sign injects either end into the end where the targets lie. -/
theorem injects (l : Blue c) (n : ¬ Interleaving M c)
    (k : Blue b) (r : Red d) [Finite (Index M b)] :
    Function.Injective (fun i : Index M c ↦ target k r (pick i)) := by
  intro i j e
  change target k r (pick i) = target k r (pick j) at e
  have x := targetLabel k r (pick i)
  rw [e] at x
  by_contra ne
  rcases covers l n ne with h|h
  · exact distinct h r x (targetLabel k r (pick j))
  exact distinct h r (targetLabel k r (pick j)) x

theorem card_eq (l : Blue c) (m : ¬ Interleaving M c)
    (k : Blue b) (n : ¬ Interleaving M b) [Fintype (Index M b)] [Fintype (Index M c)] :
    Fintype.card (Index M c) = Fintype.card (Index M b) :=
  Nat.le_antisymm (Fintype.card_le_of_injective _ (injects l m k (.inl rfl)))
    (Fintype.card_le_of_injective _ (injects k n l (.inl rfl)))

theorem targetNe (k : Blue b) (r : Red d) [Finite (Index M b)] (i : Index M b) :
    target k r (pick i) ≠ i := by
  intro e
  have h := targetLabel k r (pick i)
  rw [e,diag k (far i)] at h
  exact rb r k h.symm

theorem oppositeNe (k : Blue b) [Finite (Index M b)] (p : Probe M) :
    target k (.inl rfl) p ≠ target k (.inr rfl) p := by
  intro e
  have h := targetLabel k (.inl rfl) p
  rw [e,targetLabel k (.inr rfl)] at h
  contradiction

theorem pair (k : Blue b) (n : ¬ Interleaving M b)
    [Finite (Index M b)] (i j : Index M b) (ne : i ≠ j) :
    target k (.inl rfl) (pick i) = j ∨ target k (.inr rfl) (pick i) = j ∨
    target k (.inl rfl) (pick j) = i ∨ target k (.inr rfl) (pick j) = i := by
  rcases covers k n ne with (e|e)|(e|e)
  · exact .inl ((hit k n _ _ _).mp e)
  · exact .inr (.inl ((hit k n _ _ _).mp e))
  · exact .inr (.inr (.inl ((hit k n _ _ _).mp e)))
  exact .inr (.inr (.inr ((hit k n _ _ _).mp e)))

theorem link (k : Blue b) (n : ¬ Interleaving M b)
    [Finite (Index M b)] (i j : Index M b)
    (e : target k (.inl rfl) (pick i) = target k (.inr rfl) (pick j)) (ne : i ≠ j) :
    target k (.inr rfl) (pick i) = j ∨ target k (.inl rfl) (pick j) = i := by
  have u := targetLabel k (.inl rfl) (pick i)
  rw [e] at u
  have v := targetLabel k (.inr rfl) (pick j)
  rcases covers k n ne with h|h
  · exact .inl ((hit k n _ _ _).mp ((cycle h (.inl u) (.inr v)).2.symm.trans v))
  exact .inr ((hit k n _ _ _).mp ((cycle h (.inr v) (.inl u)).2.symm.trans u))

end
end EndColumn
end RACatalog.S0N2.RA79
