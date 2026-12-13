/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IsolatedFew
public import Solution.Theory.RA79.HexagonWitness

/-!
# Choosing the initial point and its four targets in three cells

Index the cells by the two high targets of opposite signs at a point
with no mixed high class, then by its low targets. All later samples
must still have both signs at each end somewhere among these cells.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {P Q : Ultrafilter X}

namespace Cell
structure Triple (M : code.Rep X) (b : ℕ) where
  c : Fin 3 ≃ Cell M b
  x : X
  U : Ultrafilter X
  V : Ultrafilter X
  Y : Ultrafilter X
  Z : Ultrafilter X
  hU : U ∈ probes (c 0).high
  hV : V ∈ probes (c 1).high
  hY : Y ∈ probes (c 2).low
  hZ : Z ∈ probes (c 2).low
  u : first M (pure x) U = 1
  v : first M (pure x) V = 2
  y : first M (pure x) Y = 1
  z : first M (pure x) Z = 2
  split : ∀ i, Supports M (pure x) (c i).high 1 → Supports M (pure x) (c i).high 2 → False

theorem chooseTriple [Nonempty X] [Fintype (Cell M b)] (k : Blue b) (s : Supplied M b)
    (few : Fintype.card (Cell M b) ≤ 3) : Nonempty (Triple M b) := by
  obtain ⟨x,h⟩ := notAllBoth k few
  obtain ⟨⟨i,U,a,u⟩,⟨l,Y,t,y⟩⟩ := s x 1 (.inl rfl)
  obtain ⟨⟨j,V,g,v⟩,⟨m,Z,w,z⟩⟩ := s x 2 (.inr rfl)
  have ij : i ≠ j := by
    rintro rfl
    exact h i ((Supports.pair (P := pure x) (.inl rfl : Red 1)
      (Supports.of_hit a u) (Supports.of_hit g v)) : Both (pure x) i.high)
  have il : i ≠ l := by
    rintro rfl
    exact i.isolated.no_hits k a t (.inl u) (.inl y)
  have jl : j ≠ l := by
    rintro rfl
    exact j.isolated.no_hits k g t (.inr v) (.inl y)
  let f : Fin 3 → Cell M b := ![i,j,l]
  have inj : Function.Injective f := by
    intro p q
    fin_cases p <;> fin_cases q <;> simp [f,ij,il,jl,ij.symm,il.symm,jl.symm]
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_fin]; exact le_antisymm (three_le k s) few⟩
  have ml : m = l := by
    obtain ⟨p,e⟩ := bij.2 m
    fin_cases p
    · change i = m at e
      subst m
      exact (i.isolated.no_hits k a w (.inl u) (.inr z)).elim
    · change j = m at e
      subst m
      exact (j.isolated.no_hits k g w (.inr v) (.inr z)).elim
    exact e.symm
  subst m
  refine ⟨Equiv.ofBijective f bij,x,U,V,Y,Z,a,g,t,w,u,v,y,z,?_⟩
  exact fun p r q ↦ h (f p) (Supports.pair (.inl rfl : Red 1) r q)

namespace Triple

theorem cover {c : ℕ} (i : Fin 3 → Vertex M c) (P : Ultrafilter X)
    (all : ∀ x : X, ∃ j, Supports M (pure x) (i j) d) :
    ¬ Supports M P (i 0) d → ¬ Supports M P (i 1) d → ¬ Supports M P (i 2) d → False := by
  intro n m l
  obtain ⟨j,h⟩ := Supports.some_index i all P
  fin_cases j
  · exact n h
  · exact m h
  exact l h

variable (T : Triple M b) (s : Supplied M b)
include T s

theorem high (P : Ultrafilter X) (r : Red d) :
    ¬ Supports M P (T.c 0).high d → ¬ Supports M P (T.c 1).high d →
    ¬ Supports M P (T.c 2).high d → False := by
  apply cover (fun i ↦ (T.c i).high) P
  intro x
  obtain ⟨c,t⟩ := (s x d r).1
  obtain ⟨j,rfl⟩ := T.c.surjective c
  exact ⟨j,t⟩

theorem low (P : Ultrafilter X) (r : Red d) :
    ¬ Supports M P (T.c 0).low d → ¬ Supports M P (T.c 1).low d →
    ¬ Supports M P (T.c 2).low d → False := by
  apply cover (fun i ↦ (T.c i).low) P
  intro x
  obtain ⟨c,t⟩ := (s x d r).2
  obtain ⟨j,rfl⟩ := T.c.surjective c
  exact ⟨j,t⟩

end Triple
end Cell

open Hexagon.Frame in
theorem demand (k : Blue b) (i j l : Fin 4) (e : Joint M P Q (label b 1 i))
    (ok : Checks.legal i l j = true) :
    ∃ W, Joint M P W (label b 1 j) ∧ Joint M Q W (label b 1 l) := by
  have lo : ∀ i, label b 1 i < code.k := by
    rcases k with rfl|rfl <;> decide +kernel
  rw [← label_table k (.inl rfl : Red 1)] at ok
  exact e.witness (lo j) (lo l) (sound.lawful.cyc_right (lo i) (lo l) (lo j) ok)

theorem denyOfRed {v : ℕ} (r : Red v) (k : Blue b) (e : v = b) : False :=
  rb r k e

theorem applyUnit {A : Prop} (a : A) : ¬ A → False := fun n ↦ n a

theorem applyOr {A B : Prop} (a : A ∨ B) : ¬ A → ¬ B → False :=
  fun n m ↦ a.elim n m

theorem applyCompulsory {A : ℕ → Prop} (a : ∃ d, Red d ∧ A d) :
    ¬ A 1 → ¬ A 2 → False := by
  obtain ⟨d,r,t⟩ := a
  rcases r with rfl|rfl
  · exact fun n _ ↦ n t
  exact fun _ n ↦ n t

theorem supportsHit {i : Vertex M b} (P : Ultrafilter X) (h : Q ∈ probes i) (_r : Red d) :
    first M P Q = d → ¬ Supports M P i d → False :=
  fun t n ↦ n (Supports.of_hit h t)

theorem jointBlock {S : Ultrafilter X} {a : ℕ} {i : Vertex M a}
    (P Q : Ultrafilter X) (_r : Red d)
    (h : Joint M P Q d → Supports M P i d → first M Q S ≠ b) :
    first M P Q = d → Supports M P i d → first M Q S = b → False :=
  fun e ↦ h (orderedJoint e)

theorem jointBlockRev {S : Ultrafilter X} {a : ℕ} {i : Vertex M a}
    (P Q : Ultrafilter X) (_r : Red d)
    (h : Joint M Q P (3 - d) → Supports M Q i (3 - d) → first M P S ≠ b) :
    first M P Q = d → Supports M Q i (3 - d) → first M P S = b → False :=
  fun e ↦ h ((orderedJoint e).revRed _r)

theorem supportedMark {v : ℕ} {S : Ultrafilter X} {i : Vertex M b} (P : Ultrafilter X)
    (h : Supports M P i d → first M P S ≠ b ∧ first M P S ≠ v) :
    Supports M P i d → first M P S = b → False :=
  fun t ↦ (h t).1

theorem supportedSign {S : Ultrafilter X} {i : Vertex M b} (P : Ultrafilter X)
    (h : Supports M P i d → first M P S ≠ b ∧ first M P S ≠ d) :
    Supports M P i d → first M P S = d → False :=
  fun t ↦ (h t).2

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
