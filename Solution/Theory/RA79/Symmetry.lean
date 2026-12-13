/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Extremes
public import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-!
# Reflections and three-colourings of 79₈₃

In a proper three-colouring, some pair of colour classes cannot be
interchanged by a reflection preserving the partition. In an abelian
Cayley representation every proper three-colouring would have all
these reflections, since red triangles force constant colour increments.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X) {k : X → Fin 3}

/-- A reflection reverses all arrows and permutes the colour classes. -/
structure Reflection (k : X → Fin 3) (f : X → X) : Prop where
  inv : Function.Involutive f
  rev : ∀ x y, M.L (f x) (f y) = M.L y x
  perm : ∀ x y, k (f x) = k (f y) ↔ k x = k y

/-- A pure extreme cannot be reflected to a pure opposite extreme
of its target colour. Test against all three possible maps at once. -/
theorem noReflections [Nonempty X] (proper : ProperThree M k)
    (symm : ∀ x y, ∃ f, Reflection M k f ∧ f x = y) : False := by
  classical
  obtain ⟨i,b,blue,recurs⟩ := recurringCut M proper
  obtain ⟨c,_⟩ := cutExists M proper ∅
  choose v _ hv using c.full
  choose f r e using fun j ↦ symm (v j) (v i)
  let F := c.G ∪ Finset.univ.biUnion (fun j ↦ c.G.image (f j))
  obtain ⟨z,_,_,p,h⟩ := recurs F
  let g := f (k z)
  have R : Reflection M k g := r _
  have gi : k (g z) = i := by
    have eq := (R.perm z (v (k z))).mpr (hv _).symm
    rw [eq,show g (v (k z)) = v i from e _,hv]
  have mem (x) (hx : x ∈ c.G) : g x ∈ F :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨k z,Finset.mem_univ _,Finset.mem_image_of_mem _ hx⟩)
  have orig : Pure M k c.F z i := fun x hx ↦ p x (Finset.mem_union_left _ (c.sub hx))
  have ref (x) : M.L x (g z) = M.L z (g x) := by
    simpa only [R.inv x] using R.rev (g x) z
  have copy : Pure M k c.F (g z) (k (g (v i))) := by
    intro x hx
    rw [ref,show Red (M.L z (g x)) ↔ Red (M.L (g x) z) from
      ⟨reverseRed M,reverseRed M⟩,p (g x) (mem x (c.sub hx))]
    simpa only [R.inv x,hv] using (R.perm (g x) (v i)).symm
  have ext : Extreme M c.G (7-b) z := by
    intro x hx
    have a : x ∈ F := Finset.mem_union_left _ hx
    exact or_iff_not_imp_left.mpr fun n ↦ h x a (mt (p x a).mpr n)
  have opp : Extreme M c.G b (g z) := by
    intro x hx
    rw [ref]
    by_cases a : k (g x) = i
    · exact .inl (reverseRed M ((p _ (mem x hx)).mpr a))
    have l := h _ (mem x hx) a
    right
    rw [M.L_conv sound.lawful (g x) z,l]
    rcases blue with rfl | rfl <;> decide
  rcases blue with rfl | rfl
  · have t := (c.lowCross ext orig opp).mpr gi
    rcases (c.cross ext opp).mp t with a | a
    · exact exclusive M copy a.1
    · exact exclusive M orig a.1
  · have t := (c.highCross ext orig opp).mpr gi
    rcases (c.cross opp ext).mp t with a | a
    · exact exclusive M orig a.1
    · exact exclusive M copy a.1

section Abelian

variable [AddCommGroup X]

def TranslationInvariant :=
  ∀ x y t, M.L (x + t) (y + t) = M.L x y

omit [AddCommGroup X] in
private theorem commonRed (x y : X) :
    ∃ z, Red (M.L x z) ∧ Red (M.L z y) := by
  have table : ∀ d : Fin 5, ∃ a b : Fin 5, Red a.val ∧ Red b.val ∧
      code.cyc a b d = true := by unfold Red; decide +kernel
  obtain ⟨a,b,ra,rb,ok⟩ := table ⟨_,M.lt x y⟩
  obtain ⟨z,u,v⟩ := M.wit x y a b a.isLt b.isLt ok
  exact ⟨z,u.symm ▸ ra,v.symm ▸ rb⟩

variable (tr : TranslationInvariant M) (proper : ProperThree M k)
include tr proper

set_option synthInstance.maxSize 10000 in
/-- Translating a red triangle by a red step changes all three
colours, so the permutation is a nontrivial cyclic shift. -/
private theorem redIncrement {t : X} (rt : Red (M.L 0 t)) (x y : X) :
    k (x+t) - k x = k (y+t) - k y := by
  have move (x) : k x ≠ k (x+t) := by
    apply proper
    simpa only [zero_add,add_comm t x] using
      (show Red (M.L (0+x) (t+x)) by rw [tr]; exact rt)
  have edge (x y) (r : Red (M.L x y)) :
      k (x+t) - k x = k (y+t) - k y := by
    obtain ⟨z,u,v⟩ := commonRed M x y
    have shift : ∀ a b c d e f : Fin 3, a ≠ b → a ≠ c → c ≠ b →
        d ≠ e → d ≠ f → f ≠ e → a ≠ d → b ≠ e → c ≠ f → d - a = e - b := by
      decide +kernel
    exact shift _ _ _ _ _ _ (proper x y r) (proper x z u) (proper z y v)
      (proper _ _ (by rw [tr]; exact r)) (proper _ _ (by rw [tr]; exact u))
      (proper _ _ (by rw [tr]; exact v)) (move x) (move y) (move z)
  obtain ⟨z,u,v⟩ := commonRed M x y
  exact (edge x z u).trans (edge z y v)

theorem translateColour (x y t : X) (h : k x = k y) : k (x+t) = k (y+t) := by
  have step (x y d : X) (r : Red (M.L 0 d)) (e : k x = k y) : k (x+d) = k (y+d) := by
    have m := redIncrement M tr proper r x y
    rw [e] at m
    exact sub_left_inj.mp m
  obtain ⟨z,u,v⟩ := commonRed M 0 t
  have w : Red (M.L 0 (t-z)) := by
    rw [← tr 0 (t-z) z,zero_add,sub_add_cancel]
    exact v
  simpa only [add_assoc,add_sub_cancel] using
    step (x+z) (y+z) (t-z) w (step x y z u h)

theorem noAbelianThree : False := by
  apply noReflections M proper
  intro x y
  let f := fun u ↦ x + y - u
  have inv : Function.Involutive f := fun u ↦ sub_sub_cancel _ _
  have perm (u v) (h : k u = k v) : k (f u) = k (f v) := by
    have q := translateColour M tr proper v u (x+y-u-v) h.symm
    rwa [show v + (x+y-u-v) = f u by unfold f; abel,
      show u + (x+y-u-v) = f v by unfold f; abel] at q
  refine ⟨f,⟨inv,fun u v ↦ ?_,fun u v ↦ ⟨fun h ↦ ?_,perm u v⟩⟩,by unfold f; abel⟩
  · have q := tr v u (x+y-u-v)
    rwa [show v + (x+y-u-v) = f u by unfold f; abel,
      show u + (x+y-u-v) = f v by unfold f; abel] at q
  · simpa only [inv u,inv v] using perm (f u) (f v) h

omit tr proper in
theorem catalogAbelianFour {N : AtomicNetwork ra79 X} (sat : N.Saturated) :
    let R := sound.repOfNetwork sat
    TranslationInvariant R → ∃ F : Finset X, ∀ k : X → Fin 3,
      ∃ x ∈ F, ∃ y ∈ F, Red (R.L x y) ∧ k x = k y := by
  intro R inv
  exact finiteObstruction R fun _ p ↦ noAbelianThree R inv p

end Abelian

end RACatalog.S0N2.RA79
