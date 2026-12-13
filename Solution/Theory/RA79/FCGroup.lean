/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Abelian
public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# No bi-invariant representation of 79₈₃ on an FC-group

Conjugation preserves the blue order on each signed red neighbourhood of
the identity. A red element moved by a conjugation thus has an infinite
orbit. Red elements generate the group, so even restricting conjugations
to powers of red elements suffices to rule out finite orbits.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

variable {G : Type*} [Group G] {M : code.Rep G}

/-- Both left and right translations preserve all labels. -/
structure BiInvariant (M : code.Rep G) : Prop where
  left : ∀ g x y, M.L (g * x) (g * y) = M.L x y
  right : ∀ x y g, M.L (x * g) (y * g) = M.L x y

namespace BiInvariant

variable (tr : BiInvariant M)

include tr

/-- A red element moved by conjugation has a strictly monotone orbit. -/
theorem orderedOrbit {x g : G} (rx : Red (M.L 1 x)) (ne : g * x ≠ x * g) :
    ∃ b : ℕ, (b = 3 ∨ b = 4) ∧ ∀ i j : ℕ, i < j →
      M.L (g ^ i * x * (g ^ i)⁻¹) (g ^ j * x * (g ^ j)⁻¹) = b := by
  let p (n : ℕ) := g ^ n * x * (g ^ n)⁻¹
  have same (n : ℕ) : M.L 1 (p n) = M.L 1 x := by
    simpa only [mul_one,mul_inv_cancel,p] using
      (tr.right (g ^ n * 1) (g ^ n * x) (g ^ n)⁻¹).trans (tr.left _ _ _)
  have nr (i j) := comparable M rx (same i) (same j)
  let b := M.L (p 0) (p 1)
  have blue : b = 3 ∨ b = 4 := by
    have nz : p 0 ≠ p 1 := by
      simp only [p,pow_zero,one_mul,inv_one,mul_one,pow_one]
      exact fun e ↦ ne (by rw [← mul_inv_eq_iff_eq_mul]; exact e.symm)
    have h := mt (M.eq_zero_iff _ _).mp nz
    have l := M.lt (p 0) (p 1)
    change M.L (p 0) (p 1) < 5 at l
    have n := nr 0 1
    unfold Red at n
    unfold b
    omega
  have nextLabel (n : ℕ) : M.L (p n) (p (n+1)) = b := by
    have eq : p (n+1) = g ^ n * (g * x * g⁻¹) * (g ^ n)⁻¹ := by
      simp only [p,pow_succ,mul_inv_rev,mul_assoc]
    rw [eq]
    change M.L (g ^ n * x * (g ^ n)⁻¹) _ = _
    rw [tr.right,tr.left]
    simp [b,p]
  refine ⟨b,blue,fun i j h ↦ ?_⟩
  change M.L (p i) (p j) = b
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · subst j
      exact nextLabel i
    exact step M blue (ih (by omega)) (nextLabel j) (nr _ _)

private theorem noncommuting :
    ∃ x g, Red (M.L 1 x) ∧ Red (M.L 1 g) ∧ g * x ≠ x * g := by
  by_contra! comm
  have factor (y : G) : ∃ u v, Red (M.L 1 u) ∧ Red (M.L 1 v) ∧ u * v = y := by
    have table : ∀ d : Fin 5, ∃ a b : Fin 5, Red a.val ∧ Red b.val ∧
        code.cyc a b d = true := by unfold Red; decide +kernel
    obtain ⟨a,b,ra,rb,ok⟩ := table ⟨_,M.lt 1 y⟩
    obtain ⟨u,h,k⟩ := M.wit 1 y a b a.isLt b.isLt ok
    refine ⟨u,u⁻¹ * y,h.symm ▸ ra,?_,mul_inv_cancel_left _ _⟩
    rw [← tr.left u,mul_one,mul_inv_cancel_left,k]
    exact rb
  have extendComm (x : G) (c : ∀ g, Red (M.L 1 g) → Commute g x) (y : G) :
      Commute y x := by
    obtain ⟨u,v,ru,rv,rfl⟩ := factor y
    exact (c u ru).mul_left (c v rv)
  let _ : CommGroup G := { ‹Group G› with
    mul_comm := fun x y ↦ (extendComm y (fun g rg ↦ (extendComm g
      (fun z rz ↦ comm g z rg rz) y).symm) x).eq }
  exact noAbelian (X := Additive G) (M := M) tr.right

/-- Some red conjugation generates infinitely many conjugates of a red element. -/
theorem infiniteOrbit :
    ∃ x g, Red (M.L 1 x) ∧ Red (M.L 1 g) ∧
      Function.Injective (fun n : ℕ ↦ g ^ n * x * (g ^ n)⁻¹) := by
  obtain ⟨x,g,rx,rg,ne⟩ := tr.noncommuting
  obtain ⟨b,blue,h⟩ := tr.orderedOrbit rx ne
  have diff (i j) (lt : i < j) : g ^ i * x * (g ^ i)⁻¹ ≠ g ^ j * x * (g ^ j)⁻¹ := by
    intro e
    have l := h i j lt
    rw [e,M.L_self] at l
    omega
  refine ⟨x,g,rx,rg,fun i j e ↦ ?_⟩
  exact le_antisymm (le_of_not_gt fun lt ↦ diff _ _ lt e.symm)
    (le_of_not_gt fun lt ↦ diff _ _ lt e)

end BiInvariant

/-- An FC-group has finite conjugacy classes. -/
theorem noFCGroup (tr : BiInvariant M)
    (fc : ∀ x : G, (Set.range fun g : G ↦ g * x * g⁻¹).Finite) : False := by
  obtain ⟨x,g,_,_,h⟩ := tr.infiniteOrbit
  exact (Set.infinite_range_of_injective h).mono
    (by rintro _ ⟨n,rfl⟩; exact ⟨g ^ n,rfl⟩) (fc x)

open Cslib.RelationAlgebra in
theorem catalogNoFCGroup {N : AtomicNetwork ra79 G} (sat : N.Saturated)
    (fc : ∀ x : G, (Set.range fun g : G ↦ g * x * g⁻¹).Finite) :
    ¬ BiInvariant (sound.repOfNetwork sat) :=
  fun tr ↦ noFCGroup tr fc

end RACatalog.S0N2.RA79
