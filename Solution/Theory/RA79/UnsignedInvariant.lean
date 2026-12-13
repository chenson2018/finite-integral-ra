/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.UnsignedTargets
public import Solution.Theory.RA79.EndReturnColumn

/-! # Changing the representative of an unsigned support -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
namespace UnsignedEnd
noncomputable section
variable {X : Type*} {M : code.Rep X} {a b c d : ℕ} {p q : Probe M}

variable [Finite (Index M b)]

theorem aimSurjective (l : Blue c) (m : ¬ Interleaving M c) (k : Blue b)
    (n : ¬ Interleaving M b) (r : Red a) :
    Function.Surjective (fun i : Index M c ↦ aim k r (pick i)) := by
  let := finite l m
  let := Fintype.ofFinite (Index M c)
  let := Fintype.ofFinite (Index M b)
  exact ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injects l m k r,card_eq l m k n⟩).2

/-- The other representatives already use up all but one target. -/
theorem aimInvariant (l : Blue c) (m : ¬ Interleaving M c) (k : Blue b)
    (n : ¬ Interleaving M b) (r : Red a) (f : Far p c) (i : Index M c)
    (h : p.support = i.val) : aim k r p = aim k r (pick i) := by
  obtain ⟨j,e⟩ := aimSurjective l m k n r (aim k r p)
  have v : p.support = (pick j).support := agree l m f (far j)
    (fun hit ↦ distinct k r hit e.symm) (fun hit ↦ distinct k r hit e)
  have u : i = j := Subtype.ext (h.symm.trans (v.trans (picked j)))
  exact u.symm ▸ e.symm

theorem aimPoint (k : Blue b) (r : Red a) (x : X) :
    aim k r (EndColumn.atPoint M x) = target (M := M) k r x :=
  (aim_eq k r (EndColumn.atPoint M x)).exists.choose_spec.symm

/-- The two probes need not realize the selected sign on their iterated
edge. A change of representative realizes it for an ordinary sample and
preserves any property uniform on representatives. -/
theorem sample (k : Blue b) (r : Red a) (i : Index M b) (e : aim k r p = i)
    {P : X → Prop} (g : ∀ᶠ j in U X, P (p.val j)) :
    ∃ (x : X) (t : Probe M), P x ∧ Far t b ∧ t.support = i.val ∧
      (EndColumn.atPoint M x).L t = a := by
  obtain ⟨j,h,f⟩ := (g.and (aim_eq k r p)).exists
  obtain ⟨t,u,v,w⟩ := targetRealized (M := M) k r (p.val j)
  exact ⟨_,t,h,u,v.trans (congrArg Subtype.val (f.trans e)),w⟩

/-- The forbidden coincidences of targets hold for both possible signs
at a singleton contact, even if a fixed representative shows only one. -/
theorem virtualEdge (k : Blue b) (n : ¬ Interleaving M b) (r : Red a)
    (i : Index M b) (e : aim k r p = i)
    (l : Blue c) (m : ¬ Interleaving M c) [Finite (Index M c)] (s : Red d) :
    aim l r p ≠ aim l s (pick i) ∧ aim l (rr r) (pick i) ≠ aim l s p := by
  obtain ⟨x,t,⟨u,v⟩,f,h,g⟩ := sample k r i e
    (P := fun x ↦ target (M := M) l r x = aim l r p ∧ target (M := M) l s x = aim l s p)
    ((aim_eq l r p).and (aim_eq l s p))
  have u' := (aimPoint (M := M) l r x).trans u
  have v' := (aimPoint (M := M) l s x).trans v
  have l₁ := aimInvariant k n l m s f i h
  have l₂ := aimInvariant k n l m (rr r) f i h
  rw [← u',← v',← l₁,← l₂]
  exact ⟨aimNe l r s g,aimNeRev l r s g⟩

end
end UnsignedEnd
end RACatalog.S0N2.RA79
