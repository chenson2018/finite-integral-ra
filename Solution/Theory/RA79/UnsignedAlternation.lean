/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.UnsignedFive

/-! # Red and blue at alternate positions of an infinite blue chain -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
variable {X : Type*} {M : code.Rep X} {b : ℕ}

/-- The blue label at every other position agrees with the direction of
the chain. The red label on the remaining positions has a fixed sign. -/
def RedBlueAlternation (M : code.Rep X) (b : ℕ) :=
  ∃ (z : X) (c : ℕ) (x y : ℕ → X), Red c ∧
    (∀ i, M.L z (x i) = c ∧ M.L z (y i) = b ∧ M.L (x i) (y i) = b) ∧
    ∀ i j, i < j → M.L (x i) (x j) = b ∧ M.L (x i) (y j) = b ∧
      M.L (y i) (x j) = b ∧ M.L (y i) (y j) = b

namespace UnsignedEnd
open EndColumn (col atPoint)

private theorem sees (p : Probe M) (z : X) : Red (col p z) ↔ p.support z := by
  constructor
  · exact fun r ↦ (EndColumn.read p z).mono fun _ e ↦ e.symm ▸ r
  intro u
  obtain ⟨_,e,r⟩ := ((EndColumn.read p z).and u).exists
  exact e ▸ r

theorem Interleaving.alternates (h : Interleaving M b) : RedBlueAlternation M b := by
  obtain ⟨k,p,q,f,g,l,r,ne⟩ := h
  have get {s t : Probe M} (u : Far s b) (v : Far t b) (x : s.L t = b) (y : t.L s = b)
      (z : X) (a : s.support z) (d : ¬ t.support z) : RedBlueAlternation M b := by
    obtain ⟨i,j,w,h⟩ := EndColumn.interleave k u v (fun e ↦ rb e k x) (fun e ↦ rb e k y) z
    have eq : col t z = b := (EndColumn.values v (atPoint M z)).resolve_left
      (fun e ↦ d ((sees t z).mp e))
    rw [eq] at w
    exact ⟨z,_,i,j,(sees s z).mpr a,w,h⟩
  by_contra bad
  apply ne
  funext z
  exact propext ⟨fun a ↦ by_contra fun d ↦ bad (get f g l r z a d),
    fun a ↦ by_contra fun d ↦ bad (get g f r l z a d)⟩

theorem sizeFour [Nonempty X] (h : ¬ Interleaving M 3) (l : ¬ Interleaving M 4)
    [Fintype (Index M 3)] [Fintype (Index M 4)] :
    Fintype.card (Index M 3) = 4 ∧ Fintype.card (Index M 4) = 4 := by
  have eq := card_eq (.inl rfl) h (.inr rfl) l
  have lo := lower (M := M) (b := 3) (.inl rfl)
  have hi := upper (.inl rfl) h
  have ne : Fintype.card (Index M 3) ≠ 5 := fun e ↦ noFive h l e (eq.symm.trans e)
  omega

end UnsignedEnd
end RACatalog.S0N2.RA79
