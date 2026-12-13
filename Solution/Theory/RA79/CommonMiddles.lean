/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.UniformRed
public import Solution.Theory.RA79.MixedSamples
public import Solution.Theory.RA79.SilentPairs

/-!
# Three independent sets with a common middle for every finite test

A middle probe lying above high samples and below low samples gives
one bounded blue chain supplying the middle points. Each of the
three sets is independent for red and the outer two are red across.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {H L W : Ultrafilter X}

theorem independentMember {P Q : Ultrafilter X} (r : Red (first M P Q)) :
    ∃ A : Set X, A ∈ P ∧ Independent M (· ∈ A) := by
  refine ⟨{x | ∀ᶠ y in Q, M.L x y = first M P Q},read M P Q,?_⟩
  intro x y u v
  change ∀ᶠ z in Q, M.L x z = first M P Q at u
  change ∀ᶠ z in Q, M.L y z = first M P Q at v
  obtain ⟨z,g,h⟩ := (u.and v).exists
  exact sameRed M (g.symm ▸ r) (g.trans h.symm)

theorem betweenHits (k : Blue b) (hi : AtEnd M b H) (lo : AtEnd M (7 - b) L)
    (u : first M H W = b) (v : first M L W = 7 - b) :
    Red (first M H L) ∧ Red (first M L H) := by
  constructor
  · refine (lo.colour H).resolve_right fun h ↦ ?_
    have t := triangle M H L W
    rw [h,u,v] at t
    rcases k with rfl|rfl <;> contradiction
  refine (hi.colour L).resolve_right fun h ↦ ?_
  have t := triangle M L H W
  rw [h,u,v] at t
  rcases k with rfl|rfl <;> contradiction

theorem middleHits (k : Blue b) (hi : AtEnd M b H) (lo : AtEnd M (7 - b) L)
    (u : first M H W = b) (v : first M L W = 7 - b) (esc : Escapes W) :
    Red (first M W H) ∨ Red (first M W L) := by
  by_contra! no
  have a := (hi.colour W).resolve_left no.1
  have c := (lo.colour W).resolve_left no.2
  have r := rangeFirst esc M W
  have d := noSelf M W
  have t := triangle M W H W
  have s := triangle M W L W
  rw [u,a] at t
  rw [v,c] at s
  have e : first M W W = 3 ∨ first M W W = 4 := by unfold Red at d; omega
  rcases k with rfl|rfl <;> rcases e with f|f <;> rw [f] at t s <;> contradiction

structure MiddleSets (M : code.Rep X) (b : ℕ) (A B C : Set X) : Prop where
  left : Independent M (· ∈ A)
  right : Independent M (· ∈ B)
  centre : Independent M (· ∈ C)
  cross : ∀ x ∈ A, ∀ y ∈ B, Red (M.L x y)
  apart : ∀ z ∈ C, z ∉ A ∧ z ∉ B
  bounded : ∃ p q, ∀ z ∈ C, M.L p z = b ∧ M.L z q = b
  common : ∀ F G E : Finset X, ∃ z ∈ C, z ∉ E ∧
    (∀ x ∈ F, x ∈ A → M.L x z = b) ∧ (∀ y ∈ G, y ∈ B → M.L z y = b)

theorem commonMiddles [Nonempty X] (k : Blue b) (hi : AtEnd M b H)
    (lo : AtEnd M (7 - b) L) (u : first M H W = b) (v : first M L W = 7 - b)
    (esc : Escapes W) :
    ∃ A B C : Set X, A ∈ H ∧ B ∈ L ∧ C ∈ W ∧ MiddleSets M b A B C := by
  classical
  obtain ⟨f,g⟩ := betweenHits k hi lo u v
  obtain ⟨S,s,i⟩ := independentMember f
  obtain ⟨T,t,j⟩ := independentMember g
  obtain ⟨U,m,l⟩ : ∃ U : Set X, U ∈ W ∧ Independent M (· ∈ U) := by
    rcases middleHits k hi lo u v esc with h|h <;> exact independentMember h
  obtain ⟨D,h,E,r,cross⟩ := eventually_prod_iff.mp (redRectangle k hi lo u v)
  have lh := read M H W
  have rl := read M L W
  rw [u] at lh
  rw [v] at rl
  obtain ⟨p,pp⟩ := lh.exists
  obtain ⟨q,qq⟩ := rl.exists
  let A := {x | x ∈ S ∧ D x ∧ M.L x q ≠ b ∧ ∀ᶠ z in W, M.L x z = b}
  let B := {y | y ∈ T ∧ E y ∧ M.L p y ≠ b ∧ ∀ᶠ z in W, M.L y z = 7 - b}
  let C := {z | z ∈ U ∧ M.L p z = b ∧ M.L z q = b}
  have ma : A ∈ H := by
    filter_upwards [s,h,hi {q},lh] with x a d e w
    refine ⟨a,d,fun bad ↦ ?_,w⟩
    have g := e q (Finset.mem_singleton_self _)
    rw [flip M k bad] at g
    unfold Red Blue at *
    omega
  have mb : B ∈ L := by
    filter_upwards [t,r,lo {p},rl] with y a d e w
    refine ⟨a,d,fun bad ↦ ?_,w⟩
    have g := e p (Finset.mem_singleton_self _)
    rw [bad] at g
    unfold Red Blue at *
    omega
  have mc : ∀ᶠ z in W, z ∈ C :=
    (show ∀ᶠ z in W, z ∈ U from m).and (pp.and
      (qq.mono fun _ a ↦ (flip M (br k) a).trans (bd k)))
  refine ⟨A,B,C,ma,mb,mc,fun x y a c ↦ i x y a.1 c.1,fun x y a c ↦ j x y a.1 c.1,
    fun x y a c ↦ l x y a.1 c.1,fun _ a _ c ↦ cross a.2.1 c.2.1,
    fun _ c ↦ ⟨fun a ↦ a.2.2.1 c.2.2,fun a ↦ a.2.2.1 c.2.1⟩,
    ⟨p,q,fun _ c ↦ c.2⟩,?_⟩
  intro F G J
  have left : ∀ᶠ z in W, ∀ x ∈ F, x ∈ A → M.L x z = b := by
    apply (eventually_all_finset F).mpr
    intro x _
    by_cases a : x ∈ A
    · exact a.2.2.2.mono fun _ e _ ↦ e
    exact Eventually.of_forall fun _ d ↦ (a d).elim
  have right : ∀ᶠ z in W, ∀ y ∈ G, y ∈ B → M.L z y = b := by
    apply (eventually_all_finset G).mpr
    intro y _
    by_cases a : y ∈ B
    · exact a.2.2.2.mono fun _ e _ ↦ (flip M (br k) e).trans (bd k)
    exact Eventually.of_forall fun _ d ↦ (a d).elim
  have avoid : ∀ᶠ z in W, z ∉ J :=
    ((eventually_all_finset J).mpr fun x _ ↦ esc x).mono fun z e d ↦ e z d rfl
  exact (mc.and (avoid.and (left.and right))).exists

end RACatalog.S0N2.RA79.PairSamples
