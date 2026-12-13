/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointSample

/-! # A recurrent empty type on each side -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

/-- Data for one side when both sides have a recurrent empty type. -/
structure Division (M : code.Rep X) (H W : X → Prop) (b : ℕ) : Prop where
  free : Independent M (Blank M H W b)
  block : Block M (fun i ↦ H i ∧ ¬ Blank M H W b i)
  miss : ∀ i, H i → ∀ d, Red d → ¬ Returns M H W (7 - b) d i →
    ∃ u, Outside M H W b u ∧ M.L i u = d
  single : ∀ i, Core M H W b i → ¬ Both M H W (7 - b) i

include k cov cut ind apart disj wy hz lx

/-- An empty type on the lower side suffices to witness each
missing low sign inside the nonrecurrent upper set. -/
theorem missingOfBlank (c : Blank M L W (7 - b) p) (h : H i) (r : Red d)
    (n : ¬ Returns M H W (7 - b) d i) :
    ∃ q, Outside M H W b q ∧ M.L i q = d := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  have no (j) (a : Core M H W b j) : ¬ Red (M.L p j) := fun e ↦
    blankCross (br k) swap rc ind disj apart wy hz c
      (by rw [bd k]; exact a) (reverseRed M e)
  obtain ⟨q,t,e,f⟩ := missingAt k cov cut ind apart disj wy lx c.1 no r h n
  exact ⟨q,⟨t,f⟩,e⟩

theorem blankStable (a : Blank M H W b i) (c : Blank M L W (7 - b) p) :
    ∃ E : Finset X, ∀ w, W w → Extreme M E b w → M.L i w = b := by
  obtain ⟨u,h,iu⟩ := missingOfBlank k cov cut ind apart disj wy hz lx c a.1.1
    (.inr rfl) (a.2 _ (.inr rfl))
  obtain ⟨v,g,iv⟩ := missingOfBlank k cov cut ind apart disj wy hz lx c a.1.1
    (.inl rfl) (a.2 _ (.inl rfl))
  exact stableOfPath k cov cut ind apart disj wy hz lx iu iv h.2 g.2

theorem division (a : Blank M H W b i) (c : Blank M L W (7 - b) p) :
    Division M H W b := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  obtain ⟨A,g,_⟩ := uniformCover k cov cut ind apart disj wy hz lx
    (I := fun _ ↦ False) (fun _ _ n ↦ n.elim) (fun _ n ↦ n.elim)
  have out (u) (m : Blank M H W b u) : ¬ A u := by
    intro t
    obtain ⟨d,r,no⟩ := g.block u t
    obtain ⟨v,e,l⟩ := missingOfBlank k cov cut ind apart disj wy hz lx c m.1.1 r (m.2 _ r)
    exact no v (by_contra fun n ↦ e.2 (g.core v e.1 n)) l
  have back (u) (h : H u) (n : ¬ A u) : Blank M H W b u := by
    have eq := g.signs i u a.1.1 (out i a) h n
    refine ⟨⟨h,g.core u h n⟩,fun d r ret ↦ ?_⟩
    have m : d ∈ LowSigns M H W b i := by rw [eq]; exact ⟨r,ret⟩
    exact a.2 d r m.2
  refine ⟨fun u v h t ↦ g.free u v ⟨h.1.1,out u h⟩ ⟨t.1.1,out v t⟩,?_,
    fun _ h _ r ↦ missingOfBlank k cov cut ind apart disj wy hz lx c h r,?_⟩
  · intro u m
    obtain ⟨d,r,no⟩ := g.block u (by_contra fun n ↦ m.2 (back u m.1 n))
    exact ⟨d,r,fun v h ↦ no v (by_contra fun n ↦ h.2 (back v h.1 n))⟩
  intro j h both
  obtain ⟨E,stable⟩ := blankStable k cov cut ind apart disj wy hz lx a c
  obtain ⟨F,ex⟩ := lateExit k cov cut ind apart disj wy hz lx
  obtain ⟨w,ww,top,jw,_⟩ := h.2 (E ∪ F)
  have iw := stable w ww fun _ t ↦ top _ (Finset.mem_union_left _ t)
  obtain ⟨q,l,wq,_⟩ := ex w ww fun _ t ↦ top _ (Finset.mem_union_right _ t)
  have jq : Red (M.L j q) := by_contra fun n ↦ cut _ _ h.1 l (step M k jw wq n)
  have rep := (upperIff (br k) swap rc ind disj apart wy lx h.1 l jq).mpr (both _ jq)
  exact cut _ _ a.1.1 l (step M k iw wq fun e ↦
    blankCross k cov cut ind apart disj wy lx a ⟨l,rep⟩ (reverseRed M e))

end RACatalog.S0N2.RA79.IndependentCut
