/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.AtomStructure
public import Cslib.Foundations.RelationAlgebra.Representation

/-!
# Networks of an atom structure

A *network* of an atom structure `A` on a type `X` labels every pair of points of `X` with an atom
of `A`, in such a way that the identity atoms label exactly the pairs `(x, x)`, every triangle is
labelled by a cycle, and every cycle through the label of a pair is witnessed by a third point.

A network on a nonempty type is the same thing as a representation of the complex algebra of `A`
by relations on that type. For a finite atom structure with a single identity atom this
characterizes representability: `AtomStructure.Network.representable` and
`AtomStructure.exists_network_of_representable`.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

universe u

namespace AtomStructure

variable {α : Type u} (A : AtomStructure α)

/-- A network of the atom structure `A` on `X`: a labelling of the pairs of points of `X` by atoms
that is consistent with the cycles of `A` and witnesses all of them. -/
structure Network (X : Type*) where
  /-- The atom labelling a pair of points. -/
  label : X → X → α
  label_mem_id_iff (x y : X) : label x y ∈ A.id ↔ x = y
  cycle (x y z : X) : (label x z, label z y, label x y) ∈ A.cycles
  witness (x y : X) (a b : α) :
    (a, b, label x y) ∈ A.cycles → ∃ z, label x z = a ∧ label z y = b

namespace Network

variable {A} {X : Type*} (N : A.Network X)

theorem label_self_mem_id (x : X) : N.label x x ∈ A.id := (N.label_mem_id_iff x x).mpr rfl

theorem label_conv [LawfulAtomStructure A] (x y : X) : N.label y x = A.conv (N.label x y) :=
  A.id_cycle_right (N.label_self_mem_id x) (A.cycle_left (N.cycle x x y))

/-- The representation of the complex algebra given by a network. -/
def hom [LawfulAtomStructure A] : RelationAlgebraHom (ComplexAlgebra A) (SetRel X X) where
  toFun x := {p | N.label p.1 p.2 ∈ x}
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_one' := by
    ext ⟨p, q⟩
    exact N.label_mem_id_iff p q
  map_mul' x y := by
    ext ⟨p, q⟩
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      obtain ⟨z, rfl, rfl⟩ := N.witness p q a b h
      exact ⟨z, ha, hb⟩
    · rintro ⟨z, hx, hy⟩
      exact ⟨_, hx, _, hy, N.cycle p q z⟩
  map_star' x := by
    ext ⟨p, q⟩
    change N.label p q ∈ star x ↔ N.label q p ∈ x
    rw [ComplexAlgebra.mem_star, N.label_conv p q]

@[simp]
theorem mem_hom [LawfulAtomStructure A] {x : ComplexAlgebra A} {p q : X} :
    (p, q) ∈ N.hom x ↔ N.label p q ∈ x := .rfl

/-- In a network on a nonempty type of an atom structure with a single identity atom, every atom
labels some pair. -/
theorem exists_label_eq [LawfulAtomStructure A] [Nonempty X] {e : α} (he : A.id = {e}) (a : α) :
    ∃ p q, N.label p q = a := by
  obtain ⟨p⟩ := ‹Nonempty X›
  obtain ⟨s, hs, h⟩ := A.exists_id_cycle_right a
  have hp : N.label p p = s := by
    have := N.label_self_mem_id p
    rw [he] at this hs
    exact this.trans hs.symm
  obtain ⟨z, -, hz⟩ := N.witness p p (A.conv a) a (hp ▸ A.cycle_left h)
  exact ⟨z, p, hz⟩

theorem hom_injective [LawfulAtomStructure A] [Nonempty X] {e : α} (he : A.id = {e}) :
    Function.Injective N.hom := by
  intro x y hxy
  ext a
  obtain ⟨p, q, rfl⟩ := N.exists_label_eq he a
  exact congr((p, q) ∈ $hxy)

/-- The complex algebra of an atom structure that has a network on a nonempty type is
representable. -/
theorem representable {α : Type u} {A : AtomStructure α} [LawfulAtomStructure A] {X : Type u}
    [Nonempty X] (N : A.Network X) {e : α} (he : A.id = {e}) :
    Representable (ComplexAlgebra A) :=
  ⟨PUnit, fun _ => X, ⟨.pi fun _ => N.hom, Function.const_injective.comp (N.hom_injective he)⟩⟩

end Network

section

variable {A} [LawfulAtomStructure A] {X : Type*}
  (f : RelationAlgebraHom (ComplexAlgebra A) (SetRel X X))

private theorem mem_hom_iff_exists [Finite α] (x : ComplexAlgebra A) (p q : X) :
    (p, q) ∈ f x ↔ ∃ a ∈ x, (p, q) ∈ f {a} := by
  obtain ⟨s⟩ := x
  induction s, Set.toFinite s using Set.Finite.induction_on with
  | empty =>
    have hbot : f ⟨∅⟩ = ⊥ := map_bot f
    rw [hbot]
    constructor
    · exact False.elim
    · rintro ⟨a, ha, -⟩
      exact ha.elim
  | @insert a s _ _ ih =>
    have hsup : f ⟨insert a s⟩ = f {a} ⊔ f ⟨s⟩ := map_sup f ({a} : ComplexAlgebra A) ⟨s⟩
    rw [hsup]
    constructor
    · rintro (h | h)
      · exact ⟨a, Set.mem_insert a s, h⟩
      · obtain ⟨b, hb, h⟩ := ih.mp h
        exact ⟨b, Set.mem_insert_of_mem a hb, h⟩
    · rintro ⟨b, rfl | hb, h⟩
      · exact .inl h
      · exact .inr (ih.mpr ⟨b, hb, h⟩)

private theorem eq_of_mem_hom_singleton {a b : α} {p q : X} (ha : (p, q) ∈ f {a})
    (hb : (p, q) ∈ f {b}) : a = b := by
  by_contra hab
  have h : ({a} : ComplexAlgebra A) ⊓ {b} = ⊥ := by
    ext c
    constructor
    · rintro ⟨rfl, hc⟩
      exact hab hc
    · exact False.elim
  have : (p, q) ∈ f ({a} ⊓ {b}) := by
    rw [map_inf]
    exact ⟨ha, hb⟩
  rw [h, map_bot] at this
  exact this

/-- A representation of the complex algebra of a finite atom structure by relations on a single
type gives a network on that type. -/
noncomputable def Network.ofHom [Finite α] : A.Network X :=
  have hex (p q : X) : ∃ a, (p, q) ∈ f {a} := by
    have : (p, q) ∈ f ⊤ := by
      rw [map_top]
      trivial
    obtain ⟨a, -, h⟩ := (mem_hom_iff_exists f ⊤ p q).mp this
    exact ⟨a, h⟩
  have hmem (x : ComplexAlgebra A) (p q : X) : (p, q) ∈ f x ↔ (hex p q).choose ∈ x := by
    rw [mem_hom_iff_exists]
    constructor
    · rintro ⟨a, ha, h⟩
      exact eq_of_mem_hom_singleton f h (hex p q).choose_spec ▸ ha
    · exact fun h => ⟨_, h, (hex p q).choose_spec⟩
  { label p q := (hex p q).choose
    label_mem_id_iff p q := by
      change (hex p q).choose ∈ (1 : ComplexAlgebra A) ↔ p = q
      rw [← hmem, map_one]
      exact SetRel.mem_one
    cycle x y z := by
      have h : (x, y) ∈ f {(hex x z).choose} * f {(hex z y).choose} :=
        ⟨z, (hex x z).choose_spec, (hex z y).choose_spec⟩
      rw [← map_mul, hmem] at h
      obtain ⟨r, rfl, s, rfl, h⟩ := h
      exact h
    witness x y a b h := by
      have h : (hex x y).choose ∈ ({a} : ComplexAlgebra A) * {b} := ⟨a, rfl, b, rfl, h⟩
      rw [← hmem, map_mul] at h
      obtain ⟨z, hz₁, hz₂⟩ := h
      exact ⟨z, (hmem _ _ _).mp hz₁, (hmem _ _ _).mp hz₂⟩ }

end

/-- If the complex algebra of a finite atom structure is representable, then the atom structure
has a network on a nonempty type. -/
theorem exists_network_of_representable {α : Type u} {A : AtomStructure α} [LawfulAtomStructure A]
    [Finite α] [Nonempty α] (h : Representable (ComplexAlgebra A)) :
    ∃ (X : Type u) (_ : Nonempty X), Nonempty (A.Network X) := by
  obtain ⟨ι, β, ⟨r⟩⟩ := h
  obtain ⟨i, ⟨x⟩⟩ : ∃ i, Nonempty (β i) := by
    by_contra hne
    simp only [not_exists, not_nonempty_iff] at hne
    have h : r.hom ⊤ = r.hom ⊥ := by
      funext i
      ext ⟨p, -⟩
      exact (hne i).elim p
    obtain ⟨e⟩ := ‹Nonempty α›
    have : e ∈ (⊥ : ComplexAlgebra A) := r.injective h ▸ (trivial : e ∈ (⊤ : ComplexAlgebra A))
    exact this
  exact ⟨β i, ⟨x⟩,
    ⟨.ofHom ((RelationAlgebraHom.eval (fun i => SetRel (β i) (β i)) i).comp r.hom)⟩⟩

end AtomStructure

end Cslib.RelationAlgebra
