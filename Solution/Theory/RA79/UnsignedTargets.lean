/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.UnsignedEnd

/-! # Eventual targets of probes at an end with finitely many supports -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
namespace UnsignedEnd
noncomputable section
variable {X : Type*} {M : code.Rep X} {a b c d : ℕ} {p q : Probe M}

theorem aimExists (k : Blue b) (r : Red a) [Finite (Index M b)] (p : Probe M) :
    ∃ t : Index M b, ∀ᶠ i in U X, target (M := M) k r (p.val i) = t :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun _ ↦ ⟨_,rfl⟩)

def aim (k : Blue b) (r : Red a) [Finite (Index M b)] (p : Probe M) : Index M b :=
  (aimExists k r p).choose

section
variable [Finite (Index M b)]

theorem aim_eq (k : Blue b) (r : Red a) (p : Probe M) :
    ∀ᶠ i in U X, target (M := M) k r (p.val i) = aim k r p :=
  (aimExists k r p).choose_spec

theorem aimUnique (k : Blue b) (r : Red a) (p : Probe M) {t : Index M b}
    (h : ∀ᶠ i in U X, target (M := M) k r (p.val i) = t) : aim k r p = t := by
  obtain ⟨_,e,g⟩ := ((aim_eq k r p).and h).exists
  exact e.symm.trans g

theorem aimNe (k : Blue b) (r : Red a) (s : Red d) (h : p.L q = a) :
    aim k r p ≠ aim k s q := by
  obtain ⟨_,e,g⟩ := ((aim_eq k r p).and (labels p q)).exists
  obtain ⟨_,f,l⟩ := ((aim_eq k s q).and g).exists
  rw [← e,← f]
  exact targetNe k r s (l.trans h)

/-- Reverse the sampled edge before taking limits. The order of the probes stays fixed. -/
theorem aimNeRev (k : Blue b) (r : Red a) (s : Red d) (h : p.L q = a) :
    aim k (rr r) q ≠ aim k s p := by
  obtain ⟨_,e,g⟩ := ((aim_eq k s p).and (labels p q)).exists
  obtain ⟨_,f,l⟩ := ((aim_eq k (rr r) q).and g).exists
  rw [← e,← f]
  exact targetNe k (rr r) s (rev r (l.trans h))

theorem aimOfLabel (k : Blue b) (n : ¬ Interleaving M b) (f : Far q b) (r : Red a)
    (h : p.L q = a) : (aim k r p).val = q.support := by
  obtain ⟨i,e,g⟩ := ((aim_eq k r p).and (labels p q)).exists
  obtain ⟨_,l,u⟩ := ((EndColumn.read q (p.val i)).and g).exists
  rw [← e]
  exact targetOfLabel k n f r (l.symm.trans (u.trans h))

theorem redOfAim (k : Blue b) (r : Red a) (e : (aim k r p).val = q.support) :
    Red (p.L q) := by
  apply q.tests.hit.mpr
  apply (aim_eq k r p).mono
  intro i h
  rw [← e,← h]
  exact targetMem k r _

theorem red_iff (k : Blue b) (n : ¬ Interleaving M b) (f : Far q b) (p : Probe M) :
    Red (p.L q) ↔ (aim k (.inl rfl) p).val = q.support ∨
      (aim k (.inr rfl) p).val = q.support := by
  constructor
  · rintro (h|h)
    · exact .inl (aimOfLabel k n f _ h)
    exact .inr (aimOfLabel k n f _ h)
  exact fun h ↦ h.elim (redOfAim k _) (redOfAim k _)

/-- A support determines the exact sign if the other sign aims elsewhere. -/
theorem labelOfAim (k : Blue b) (n : ¬ Interleaving M b) (f : Far q b) (r : Red a)
    (e : (aim k r p).val = q.support) (ne : (aim k (rr r) p).val ≠ q.support) :
    p.L q = a := by
  have h := redOfAim k r e
  by_contra m
  apply ne
  apply aimOfLabel k n f (rr r)
  unfold Red at h r
  omega

theorem hit (k : Blue b) (n : ¬ Interleaving M b) (r : Red a) (i : Index M b)
    (h : p.L (pick i) = a) : aim k r p = i :=
  Subtype.ext ((aimOfLabel k n (far i) r h).trans (picked i))

end

theorem aimNeSelf (k : Blue b) (r : Red a) [Finite (Index M b)] (i : Index M b) :
    aim k r (pick i) ≠ i := by
  intro e
  have h := redOfAim k r ((congrArg Subtype.val e).trans (picked i).symm)
  exact rb h k (EndColumn.diag k (far i))

theorem distinct (k : Blue b) (r : Red a) [Finite (Index M b)] (h : Red (p.L q)) :
    aim k r p ≠ aim k r q := by
  by_cases e : p.L q = a
  · exact aimNe k r r e
  have eq : p.L q = 3 - a := by unfold Red at h r; omega
  have ne := aimNeRev k (rr r) r eq
  rcases r with rfl|rfl <;> exact ne.symm

theorem injects (l : Blue c) (n : ¬ Interleaving M c)
    (k : Blue b) (r : Red d) [Finite (Index M b)] :
    Function.Injective (fun i : Index M c ↦ aim k r (pick i)) := by
  intro i j e
  by_contra ne
  rcases covers l n ne with h|h
  · exact distinct k r h e
  exact distinct k r h e.symm

theorem pair (k : Blue b) (n : ¬ Interleaving M b)
    [Finite (Index M b)] (i j : Index M b) (ne : i ≠ j) :
    aim k (.inl rfl) (pick i) = j ∨ aim k (.inr rfl) (pick i) = j ∨
    aim k (.inl rfl) (pick j) = i ∨ aim k (.inr rfl) (pick j) = i := by
  rcases covers k n ne with (e|e)|(e|e)
  · exact .inl (hit k n _ _ e)
  · exact .inr (.inl (hit k n _ _ e))
  · exact .inr (.inr (.inl (hit k n _ _ e)))
  exact .inr (.inr (.inr (hit k n _ _ e)))

theorem link (k : Blue b) (n : ¬ Interleaving M b)
    [Finite (Index M b)] (i j : Index M b)
    (e : aim k (.inl rfl) (pick i) = aim k (.inr rfl) (pick j)) (ne : i ≠ j) :
    aim k (.inr rfl) (pick i) = j ∨ aim k (.inl rfl) (pick j) = i := by
  rcases covers k n ne with (h|h)|(h|h)
  · exact (aimNe k (.inl rfl) (.inr rfl) h e).elim
  · exact .inl (hit k n _ _ h)
  · exact .inr (hit k n _ _ h)
  exact (aimNe k (.inr rfl) (.inl rfl) h e.symm).elim

theorem card_eq (l : Blue c) (m : ¬ Interleaving M c)
    (k : Blue b) (n : ¬ Interleaving M b) [Fintype (Index M b)] [Fintype (Index M c)] :
    Fintype.card (Index M c) = Fintype.card (Index M b) :=
  Nat.le_antisymm (Fintype.card_le_of_injective _ (injects l m k (.inl rfl)))
    (Fintype.card_le_of_injective _ (injects k n l (.inl rfl)))

end
end UnsignedEnd
end RACatalog.S0N2.RA79
