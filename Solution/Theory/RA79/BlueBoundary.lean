/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.BlueTest

/-! # Red edges at the first and last contacts of blue paths -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion
variable {X : Type*} {M : code.Rep X} {N : ℕ} {G : Finset X} {x y z : X}

/-- Entering the red neighbourhood of z from its blue future. -/
def FirstHit (M : code.Rep X) (G : Finset X) (z i : X) :=
  Red (M.L i z) ∧ ∃ h ∈ G, M.L z h = 3 ∧ M.L h i = 3

/-- Leaving the red neighbourhood of z for its blue past. -/
def LastHit (M : code.Rep X) (G : Finset X) (z i : X) :=
  Red (M.L i z) ∧ ∃ l ∈ G, M.L i l = 3 ∧ M.L l z = 3

/-- Any set that meets all the tested paths without the endpoints
contains an entire red edge on the same finite sample. -/
theorem BlueTest.edge (test : BlueTest M N G y x) {A : X → Prop}
    (ay : ¬ A y) (ax : ¬ A x)
    (stop : ∀ l ≤ N, ¬ BlueWalk M (fun t ↦ t ∉ G ∨ A t) y l x) :
    ∃ i ∈ G, ∃ j ∈ G, M.L i j = 1 ∧ A i ∧ A j := by
  by_contra no
  have ind : Independent M (fun t ↦ t ∈ G ∧ A t) := by
    rintro i j ⟨gi,ai⟩ ⟨gj,aj⟩ (e|e)
    · exact no ⟨i,gi,j,gj,e,ai,aj⟩
    exact no ⟨j,gj,i,gi,rev (.inr rfl) e,aj,ai⟩
  obtain ⟨l,b,w⟩ := test A ind ay ax
  exact stop l b w

theorem BlueTest.first (test : BlueTest M N G y x) (xz : M.L x z = 3) (zy : M.L z y = 3) :
    ∃ i ∈ G, ∃ j ∈ G, M.L i j = 1 ∧ FirstHit M G z i ∧ FirstHit M G z j := by
  have yz := flip M (.inl rfl) zy
  apply test.edge (fun h ↦ rb h.1 (.inr rfl) yz) (fun h ↦ rb h.1 (.inl rfl) xz)
  have carry {l t} (w : BlueWalk M (fun t ↦ t ∉ G ∨ FirstHit M G z t) y l t) :
      M.L z t = 3 := by
    induction w with
    | nil => exact zy
    | @snoc _ u v _ a c e ih =>
      exact step M (.inl rfl) ih e fun r ↦
        c (.inr ⟨reverseRed M r,u,by_contra fun n ↦ a (.inl n),ih,e⟩)
  intro l _ w
  have := carry w
  have := flip M (.inl rfl) xz
  omega

theorem BlueTest.last (test : BlueTest M N G y x) (xz : M.L x z = 3) (zy : M.L z y = 3) :
    ∃ i ∈ G, ∃ j ∈ G, M.L i j = 1 ∧ LastHit M G z i ∧ LastHit M G z j := by
  have yz := flip M (.inl rfl) zy
  apply test.edge (fun h ↦ rb h.1 (.inr rfl) yz) (fun h ↦ rb h.1 (.inl rfl) xz)
  have carry {l t} (w : BlueWalk M (fun t ↦ t ∉ G ∨ LastHit M G z t) y l t) :
      M.L t z ≠ 3 := by
    induction w with
    | nil => omega
    | @snoc _ u v _ a c e ih =>
      intro vz
      exact ih (step M (.inl rfl) e vz fun r ↦
        a (.inr ⟨r,v,by_contra fun n ↦ c (.inl n),e,vz⟩))
  exact fun _ _ w ↦ carry w xz

/-- One finite enlargement handles all blue intermediates z on
all ordered pairs in F. The two edges may coincide. -/
theorem boundaryPages (s : ExactPalette M 6) (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ x ∈ F, ∀ y ∈ F, ∀ z, M.L x z = 3 → M.L z y = 3 →
      (∃ i ∈ G, ∃ j ∈ G, M.L i j = 1 ∧ FirstHit M G z i ∧ FirstHit M G z j) ∧
      (∃ i ∈ G, ∃ j ∈ G, M.L i j = 1 ∧ LastHit M G z i ∧ LastHit M G z j) := by
  have n : ¬ Colourable M 5 := by
    rintro ⟨f,diff⟩
    obtain ⟨_,test⟩ := s.2
    obtain ⟨u,_,v,_,e,g⟩ := test f
    exact diff u v e g
  obtain ⟨_,test⟩ := finiteBlueTests n
  obtain ⟨G,sub,g⟩ := test F
  exact ⟨G,sub,fun x a y b _ p q ↦ ⟨(g y b x a).first p q,(g y b x a).last p q⟩⟩

end RACatalog.S0N2.RA79
