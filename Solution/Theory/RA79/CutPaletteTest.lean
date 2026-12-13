/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.TailBound

/-!
# Finite tests for three-colourable sides in 79₈₃

On a fixed finite set, the labels to any point passing a sufficiently
large triangle test agree with a global independent cut. When both blue
labels occur, the two sides of that cut are three-colourable.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Deletion

variable {X : Type*} (M : code.Rep X)

/-- One enlargement works for every outside column. The red support of
the extending column is nonempty, even if it misses the original sample. -/
theorem cutExtensionTest [Nonempty X] (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ z ∉ G, NoPage M G z →
      ∃ f : X → ℕ, (∀ x ∈ F, M.L x z = f x) ∧
        (∀ x, f x = 3 ∨ f x = 4 ∨ Red (f x)) ∧
        (∀ x y, f x = 4 → f y = 3 → M.L x y ≠ 3) ∧
        Independent M (fun x ↦ Red (f x)) ∧ ∃ y, Red (f y) := by
  classical
  by_contra! no
  choose z out sparse bad using fun D : Finset X ↦ no (F ∪ D) Finset.subset_union_left
  obtain ⟨f,cov,cut,ind,sample⟩ := independentLimit M (.inl rfl) F z out sparse
  obtain ⟨E,_,dom⟩ := dominatingAway M ∅
  obtain ⟨D,_,agree⟩ := sample (F ∪ E)
  obtain ⟨y,e,r⟩ := dom (z D)
  apply bad D f (fun x i ↦ agree x (Finset.mem_union_left _ i)) cov cut ind y
  rw [← agree y (Finset.mem_union_right _ e)]
  exact reverseRed M r

/-- Both blue sides on F admit proper red three-colourings as soon as
both occur there and z completes no red triangle on the larger test. -/
theorem cutPaletteTest [Nonempty X] (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ z ∉ G, NoPage M G z →
      (∃ x ∈ F, M.L x z = 3) → (∃ u ∈ F, M.L u z = 4) →
      ∀ b, Blue b → ColoursOn M (fun q ↦ q ∈ F ∧ M.L q z = b) 3 := by
  obtain ⟨G,sub,test⟩ := cutExtensionTest M F
  refine ⟨G,sub,?_⟩
  rintro z out no ⟨x,i,a⟩ ⟨u,j,c⟩ b k
  obtain ⟨f,agree,cov,cut,ind,y,w⟩ := test z out no
  have g := (agree x i).symm.trans a
  have m := (agree u j).symm.trans c
  have low (q) (h : f q = 3) (r : Red (f q)) := rb r (.inl rfl) h
  have high (q) (h : f q = 4) (r : Red (f q)) := rb r (.inr rfl) h
  have pal : ColoursOn M (fun q ↦ f q = b) 3 := by
    rcases k with rfl | rfl
    · have revCov (q) : f q = 4 ∨ f q = 3 ∨ Red (f q) := by
        simpa only [or_left_comm] using cov q
      have revCut (p q) (l : f p = 3) (h : f q = 4) (e : M.L p q = 4) :=
        cut q p h l (flip M (.inr rfl) e)
      exact IndependentCut.threeColours (.inr rfl) revCov revCut ind high low m w g
    exact IndependentCut.threeColours (.inl rfl) cov cut ind low high g w m
  obtain ⟨d,rule⟩ := pal
  exact ⟨d,fun p q hp hq ↦ rule p q ((agree p hp.1).symm.trans hp.2)
    ((agree q hq.1).symm.trans hq.2)⟩

/-- Six colours force both contacts on an auxiliary finite set. -/
theorem cutPaletteTestSix [Nonempty X] (six : ExactPalette M 6) (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ z ∉ G, NoPage M G z →
      ∀ b, Blue b → ColoursOn M (fun q ↦ q ∈ F ∧ M.L q z = b) 3 := by
  classical
  obtain ⟨E,force⟩ := twoExits M six ∅
  obtain ⟨G,sub,test⟩ := cutPaletteTest M (F ∪ E)
  refine ⟨G,Finset.subset_union_left.trans sub,fun z out no b k ↦ ?_⟩
  have inc : E ⊆ G := Finset.subset_union_right.trans sub
  obtain ⟨⟨x,i,_,a,_⟩,⟨y,j,_,c,_⟩⟩ := force z (fun h ↦ out (inc h))
    (fun s t h u ↦ no s t ⟨inc h.1,h.2⟩ ⟨inc u.1,u.2⟩)
  obtain ⟨d,rule⟩ := test z out no ⟨x,Finset.mem_union_right _ i,a⟩
    ⟨y,Finset.mem_union_right _ j,c⟩ b k
  exact ⟨d,fun p q hp hq ↦ rule p q ⟨Finset.mem_union_left _ hp.1,hp.2⟩
    ⟨Finset.mem_union_left _ hq.1,hq.2⟩⟩

theorem catalogCutPaletteTest [Nonempty X] {N : AtomicNetwork ra79 X} (sat : N.Saturated)
    (F : Finset X) :
    let R := sound.repOfNetwork sat
    ExactPalette R 6 → ∃ G : Finset X, F ⊆ G ∧ ∀ z ∉ G, NoPage R G z →
      ∀ b, Blue b → ColoursOn R (fun q ↦ q ∈ F ∧ R.L q z = b) 3 :=
  fun six ↦ cutPaletteTestSix _ six F

/-- On a fixed sample both sides admit three colours. Under any choice
of such colourings, red edges between the sides match in at least two
distinct colours. Otherwise one could separate the only matching colour
and still have a fifth colour for the independent separator. -/
theorem matchingColoursTest [Nonempty X] (six : ExactPalette M 6) :
    ∃ F G : Finset X, F ⊆ G ∧ ∀ z ∉ G, NoPage M G z →
      (∀ b, Blue b → ColoursOn M (fun q ↦ q ∈ F ∧ M.L q z = b) 3) ∧
      ∀ c : X → Fin 3,
        (∀ x ∈ F, ∀ y ∈ F, Blue (M.L x z) → M.L x z = M.L y z →
          Red (M.L x y) → c x ≠ c y) →
        ∀ i, ∃ x ∈ F, ∃ y ∈ F, M.L x z = 3 ∧ M.L y z = 4 ∧
          Red (M.L x y) ∧ c x = c y ∧ c x ≠ i := by
  classical
  obtain ⟨F,test⟩ := six.2
  obtain ⟨G,sub,pal⟩ := cutPaletteTestSix M six F
  refine ⟨F,G,sub,fun z out no ↦ ⟨pal z out no,fun c good i ↦ ?_⟩⟩
  let k (x) : Fin 5 :=
    if Red (M.L x z) then 4 else
    if M.L x z = 3 ∧ c x = i then 3 else ⟨(c x).val,by omega⟩
  obtain ⟨x,hx,y,hy,r,e⟩ := test k
  have cases (p) (h : p ∈ F) : Red (M.L p z) ∨ Blue (M.L p z) := by
    have lt : M.L p z < 5 := M.lt _ _
    have nz : M.L p z ≠ 0 := fun a ↦ out ((M.eq_zero_iff _ _).mp a ▸ sub h)
    unfold Red Blue
    omega
  have eq := congrArg Fin.val e
  unfold k at eq
  split_ifs at eq <;> try simp only at eq
  all_goals try first
    | exact (no x y ⟨sub hx,by assumption⟩ ⟨sub hy,by assumption⟩ r).elim
    | omega
  all_goals
    have bx := (cases x hx).resolve_left (by assumption)
    have by' := (cases y hy).resolve_left (by assumption)
    have ne : M.L x z ≠ M.L y z := fun h ↦ good x hx y hy bx h r (by omega)
    unfold Blue at bx by'
    first
    | omega
    | by_cases h : M.L x z = 3
      · exact ⟨x,hx,y,hy,h,by omega,r,by omega,by omega⟩
      exact ⟨y,hy,x,hx,by omega,by omega,reverseRed M r,by omega,by omega⟩

end RACatalog.S0N2.RA79
