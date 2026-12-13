/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CheckLabels
public import Solution.Theory.RA79.MixedSamples

/-!
# Necessary comparison tests for the profiles of ordinary points

Coordinates can be whole classes of free probes or single fixed probes.
For each coordinate record every label seen there.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.Checks
open Filter PairSamples
variable {X I : Type*} {M : code.Rep X} {C : I → Set (Ultrafilter X)}

abbrev Profile (I : Type*) := I → Set Label

def profile (M : code.Rep X) (C : I → Set (Ultrafilter X)) (x : X) : Profile I :=
  fun i ↦ {a | ∃ P ∈ C i, ∀ᶠ y in P, M.L x y = atom a}

def matched (u : Profile I) (d : Label) (v : Profile I) : Prop :=
  ∀ i, (∀ a ∈ u i, ∃ b ∈ v i, legal d b a = true) ∧
    (∀ b ∈ v i, ∃ a ∈ u i, legal d b a = true)

theorem matched_of_edge (free : ∀ i, ∀ P ∈ C i, Escapes P)
    {x y : X} {d : Label} (edge : M.L x y = atom d) :
    matched (profile M C x) d (profile M C y) := by
  intro i
  constructor
  · rintro a ⟨P, h, p⟩
    have q := (free i P h y).mono fun z n ↦ label_of_ne M n
    obtain ⟨b, g⟩ := Ultrafilter.eventually_exists_iff.mp q
    obtain ⟨z, u, v⟩ := (p.and g).exists
    exact ⟨b, ⟨P, h, g⟩, triangle M edge v u⟩
  · rintro b ⟨P, h, p⟩
    have q := (free i P h x).mono fun z n ↦ label_of_ne M n
    obtain ⟨a, g⟩ := Ultrafilter.eventually_exists_iff.mp q
    obtain ⟨z, u, v⟩ := (p.and g).exists
    exact ⟨a, ⟨P, h, g⟩, triangle M edge u v⟩

abbrev Links (I : Type*) := Profile I → Label → Profile I → Prop

def covers (M : code.Rep X) (C : I → Set (Ultrafilter X)) (D : Links I) :=
  ∀ x y d, M.L x y = atom d → D (profile M C x) d (profile M C y)

def refineLinks (D : Links I) : Links I :=
  fun u d v ↦ D u d v ∧ ∀ a b, legal d b a = true → ∃ w, D u a w ∧ D v b w

theorem covers.refine {D : Links I} (h : covers M C D) : covers M C (refineLinks D) := by
  intro x y d e
  refine ⟨h x y d e, ?_⟩
  intro a b t
  obtain ⟨z, u, v⟩ := (witness_iff M e).mpr t
  exact ⟨profile M C z, h x z a u, h y z b v⟩

theorem allRounds (free : ∀ i, ∀ P ∈ C i, Escapes P) (n : ℕ) :
    covers M C (refineLinks^[n] matched) := by
  induction n with
  | zero => exact fun _ _ _ e ↦ matched_of_edge free e
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.refine

def generic (M : code.Rep X) (C : I → Set (Ultrafilter X)) (i : I) (u : Profile I) :=
  ∃ P ∈ C i, ∀ᶠ y in P, profile M C y = u

theorem covers.target [Finite I] {D : Links I} (h : covers M C D)
    (x : X) {i : I} {d : Label} (m : d ∈ profile M C x i) :
    ∃ v, generic M C i v ∧ D (profile M C x) d v := by
  classical
  obtain ⟨P, t, b⟩ := m
  have q : ∀ᶠ y in P, ∃ v : Profile I, profile M C y = v :=
    Eventually.of_forall fun _ ↦ ⟨_,rfl⟩
  obtain ⟨v, a⟩ := Ultrafilter.eventually_exists_iff.mp q
  obtain ⟨y, e, r⟩ := (b.and a).exists
  exact ⟨v, ⟨P, t, a⟩, r ▸ h x y d e⟩

end RACatalog.S0N2.RA79.Checks
