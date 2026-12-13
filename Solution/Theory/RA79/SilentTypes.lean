/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SilentColours

/-!
# Six possibilities for the colours reached from an ordinary point

Represent a type by the colour of its positive targets and a Boolean
recording whether the negative targets have the next colour.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Palette
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b a : ℕ}
  {P Q : Ultrafilter X} {i j : Fin 3} {x : X}

abbrev Kind := Fin 3 × Bool

def dest (t : Kind) (a : ℕ) : Fin 3 :=
  if a = 1 ∨ t.2 = false then t.1 else t.1+1

variable (C : Palette M b)

def Target (x : X) (a : ℕ) (i : Fin 3) :=
  ∃ P, Quiet M b P ∧ Miss M P (C.rep i) ∧ ∀ᶠ y in P, M.L x y = a

def HasKind (x : X) (t : Kind) :=
  ∀ a, Red a → C.Target x a (dest t a)

private theorem compatible {d : ℕ}
    (u : ∀ᶠ y in P, M.L x y = a) (v : ∀ᶠ z in Q, M.L x z = d) :
    code.cyc a (first M P Q) d = true := by
  obtain ⟨y,h,s⟩ := (u.and (read M P Q)).exists
  obtain ⟨z,f,g⟩ := (s.and v).exists
  rw [← h,← g,← f]
  exact M.cyc x z y

theorem single (r : Red a) (p : C.Target x a i) (q : C.Target x a j) : i = j := by
  obtain ⟨_,u,m,h⟩ := p
  obtain ⟨_,v,n,f⟩ := q
  by_contra ne
  have t := compatible h f
  rcases C.offDiagonal u v m n ne with e|e <;> rw [e] at t <;>
    rcases r with rfl|rfl <;> contradiction

theorem successor (p : C.Target x 1 i) (q : C.Target x 2 j) :
    j = i ∨ j = i+1 := by
  obtain ⟨P,u,m,h⟩ := p
  obtain ⟨Q,v,n,f⟩ := q
  by_cases e : i = j
  · exact .inl e.symm
  have t := compatible h f
  rcases C.oriented u v m n (C.offDiagonal u v m n e) (separate M P Q) with a|a
  · exact .inr a.1
  rw [a.2] at t
  contradiction

theorem pair (p : C.Target x 1 i) (q : C.Target x 2 j) : ∃ t, C.HasKind x t := by
  rcases C.successor p q with rfl|rfl
  · refine ⟨(j,false),?_⟩
    rintro _ (rfl|rfl)
    · exact p
    exact q
  refine ⟨(i,true),?_⟩
  rintro _ (rfl|rfl)
  · exact p
  exact q

theorem uniqueKind {t s} (p : C.HasKind x t) (q : C.HasKind x s) : t = s := by
  have f : ∀ t s : Kind, dest t 1 = dest s 1 → dest t 2 = dest s 2 → t = s := by decide
  exact f t s (C.single (.inl rfl) (p _ (.inl rfl)) (q _ (.inl rfl)))
    (C.single (.inr rfl) (p _ (.inr rfl)) (q _ (.inr rfl)))

theorem genericKind (p : Quiet M b P) (m : Miss M P (C.rep i)) :
    ∀ᶠ x in P, C.HasKind x (i+1,true) := by
  obtain ⟨u,v⟩ := C.row p m
  apply ((read M P (C.rep (i+1))).and (read M P (C.rep (i+2)))).mono
  rintro x ⟨h,g⟩ _ (rfl|rfl)
  · exact ⟨_,C.quiet _,noSelf M _,h.mono fun _ e ↦ e.trans u⟩
  change C.Target x 2 (i+1+1)
  rw [(show ∀ j : Fin 3, j+1+1 = j+2 by decide) i]
  exact ⟨_,C.quiet _,noSelf M _,g.mono fun _ e ↦ e.trans v⟩

theorem allKinds (s : ∀ P, AtEnd M b P → Silent M b P) (x : X) :
    ∃! t, C.HasKind x t := by
  have one {d} (r : Red d) : ∃ i, C.Target x d i := by
    obtain ⟨p,h,e⟩ := UnsignedEnd.extremeProbe (M := M) C.blue r x
    let P := (PageCover.Probe.U X).map p.val
    have a : AtEnd M b P := fun F ↦ h F
    obtain ⟨i,m⟩ := C.existsColour P
    exact ⟨i,P,⟨a,s P a⟩,m,(EndColumn.read p x).mono fun _ u ↦ u.trans e⟩
  obtain ⟨_,p⟩ := one (.inl rfl)
  obtain ⟨_,q⟩ := one (.inr rfl)
  obtain ⟨t,z⟩ := C.pair p q
  exact ⟨t,z,fun _ y ↦ C.uniqueKind y z⟩

end RACatalog.S0N2.RA79.PairSamples.Palette
