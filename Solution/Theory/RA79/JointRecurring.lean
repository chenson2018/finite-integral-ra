/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointFive

/-! # Recurrent contacts for finite samples in the six-colour case -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

/-- A side on which every recurrent point has a returning sign.
The same red direction from a nonempty independent complement of a
block then reaches recurrent points arbitrarily late on the other side. -/
def RecurringContacts (M : code.Rep X) (L H W : X → Prop) (b : ℕ) :=
  (∀ i, ¬ Blank M H W b i) ∧
  ∀ I : X → Prop, Independent M I → (∀ i, I i → Both M L W b i) →
    ∃ A : X → Prop, UniformCover M L H W b A ∧ (∀ i, I i → A i) ∧
      (∃ i, H i ∧ ¬ A i) ∧ ∃ d, Red d ∧
        ∀ F : Finset X, OftenBetween M L W b fun p ↦
          Core M L W (7 - b) p ∧ Returns M L W b (3 - d) p ∧
          ∀ j ∈ F, H j → ¬ A j → M.L j p = d

include k cov cut ind apart disj wy hz lx

theorem recurringContacts (none : ∀ i, ¬ Blank M H W b i) : RecurringContacts M L H W b := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  refine ⟨none,fun I chain all ↦ ?_⟩
  obtain ⟨A,g,inside⟩ := uniformCover k cov cut ind apart disj wy hz lx chain all
  obtain ⟨i,h,n⟩ := g.nonempty k cov cut ind disj wy hz
  have rep := g.core i h n
  have some : ∃ d, Red d ∧ Returns M H W (7 - b) d i := by
    by_contra! bad
    exact none i ⟨⟨h,rep⟩,bad⟩
  obtain ⟨d,r,ret⟩ := some
  refine ⟨A,g,inside,⟨i,h,n⟩,d,r,fun F G ↦ ?_⟩
  obtain ⟨p,m,ip,t⟩ := g.sample i h n d r F G
  have red : Red (M.L i p) := ip.symm ▸ r
  have low := upperIff (br k) swap rc ind disj apart wy lx h m.1 red
  have high := (upperIff k cov cut ind apart disj wy hz m.1 h (reverseRed M red)).mp rep
  rw [ip] at low
  rw [rev r ip] at high
  exact ⟨p,m,⟨m.1,low.mpr ret⟩,high,t⟩

theorem sixContacts (six : ExactPalette M 6) :
    RecurringContacts M L H W b ∨ RecurringContacts M H L W (7 - b) := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  by_cases u : ∃ i, Blank M H W b i
  · obtain ⟨i,m⟩ := u
    refine .inr (recurringContacts (br k) swap rc ind disj apart wy lx hz fun p g ↦ ?_)
    obtain ⟨f,diff⟩ := fiveOfBlank k cov cut ind apart disj wy hz lx m g
    obtain ⟨F,test⟩ := six.2
    obtain ⟨v,_,w,_,r,e⟩ := test f
    exact diff v w r e
  exact .inl (recurringContacts k cov cut ind apart disj wy hz lx (not_exists.mp u))

end RACatalog.S0N2.RA79.IndependentCut
