/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PageCount
public import Solution.Theory.RA79.TailIteration

/-! # Uniform bounds for return middles in signed red neighbourhoods -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion IndependentCut

variable {X : Type*} {M : code.Rep X} {d b : ℕ} {F G E : Finset X} {x y z l h w : X}

/-- One enlarged test works for both red signs at all points of F.
Every return middle is strictly between the two extreme parts of
each tested signed neighbourhood containing it. -/
structure Window (M : code.Rep X) (F G : Finset X) : Prop where
  sub : F ⊆ G
  order : ∀ l h, Extreme M G 4 l → Extreme M G 3 h →
    Red (M.L l h) ∨ M.L l h = 3
  bound : ∀ {l h w}, Return M G l h w → ∀ x ∈ F, Red (M.L x w) →
    ∀ z, M.L x z = M.L x w → ∀ b, Blue b → Extreme M G b z → M.L w z = b

theorem signedBound (r : Red d) (k : Blue b) (x : X) (E : Finset X) :
    ∃ t, M.L x t = d ∧ ∀ w z, M.L x w = d → M.L x z = d →
      ¬ Extreme M E b w → M.L t z = b → M.L w z = b := by
  obtain ⟨t,xt,a⟩ := signedThreshold (M := M) k x r E
  refine ⟨t,xt,fun w z xw xz n tz ↦ ?_⟩
  have nt : M.L t w ≠ b := fun p ↦ n (a w xw p)
  have nr := comparable M r xt xw
  have lt : M.L t w < 5 := M.lt _ _
  have c : M.L t w = 0 ∨ M.L t w = 7-b := by
    unfold Red at nr
    unfold Blue at k
    omega
  rcases c with p|p
  · rwa [← (M.eq_zero_iff _ _).mp p]
  exact step M k (by rw [flip M (br k) p,bd k]) tz (comparable M r xw xz)

theorem window (M : code.Rep X) [Nonempty X] (F : Finset X) :
    ∃ G, Window M F G := by
  classical
  obtain ⟨E,ord⟩ := extremeOrder M
  choose t s using fun (x : X) (d : ℕ) (r : Red d) (b : ℕ) (k : Blue b) ↦
    signedBound (M := M) r k x E
  let T (x : X) : Finset X :=
    {t x 1 (.inl rfl) 3 (.inl rfl),t x 1 (.inl rfl) 4 (.inr rfl),
     t x 2 (.inr rfl) 3 (.inl rfl),t x 2 (.inr rfl) 4 (.inr rfl)}
  let G := F ∪ E ∪ F.biUnion T
  have eg : E ⊆ G := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have small {z : X} {b : ℕ} (a : Extreme M G b z) : Extreme M E b z :=
    fun y m ↦ a y (eg m)
  refine ⟨G,Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left,
    fun l h p q ↦ ord l h (small p) (small q),?_⟩
  intro l h w p x m r z e b k a
  have mem (d) (u : Red d) : t x d u b k ∈ G := by
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨x,m,?_⟩
    rcases u with rfl|rfl <;> rcases k with rfl|rfl <;> simp [T]
  obtain ⟨xt,c⟩ := s x _ r b k
  apply c w z rfl e _ ((a _ (mem _ r)).resolve_left (comparable M r xt e))
  intro ew
  rcases k with rfl|rfl
  · have f := ord l w (small p.low) ew
    rw [flip M (.inl rfl) p.down] at f
    unfold Red at f
    omega
  have f := ord w h ew (small p.high)
  rw [flip M (.inl rfl) p.up] at f
  unfold Red at f
  omega

theorem smallerReturn (p : Return M G l h w) (sub : E ⊆ G) : Return M E l h w :=
  ⟨p.edge,p.up,p.down,fun x m ↦ p.low x (sub m),fun x m ↦ p.high x (sub m)⟩

/-- Prescribe the high end and the red sign of the returning edge. -/
theorem fromHigh (a : Extreme M G 3 h) (r : Red d) :
    ∃ l w, Return M G l h w ∧ M.L h l = d := by
  obtain ⟨l,e,lo⟩ := extreme M r (.inr rfl) h G
  have red : Red (M.L h l) := e.symm ▸ r
  obtain ⟨w,u,v⟩ := middle M (.inl rfl) red
  exact ⟨l,w,⟨reverseRed M red,u,v,lo,a⟩,e⟩

theorem toLow (a : Extreme M G 4 l) (r : Red d) :
    ∃ h w, Return M G l h w ∧ M.L l h = d := by
  obtain ⟨h,e,hi⟩ := extreme M r (.inl rfl) l G
  have red : Red (M.L l h) := e.symm ▸ r
  obtain ⟨w,u,v⟩ := middle M (.inl rfl) (reverseRed M red)
  exact ⟨h,w,⟨red,u,v,a,hi⟩,e⟩

end RACatalog.S0N2.RA79.PageCover
