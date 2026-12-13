/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SingleResidue

/-! # Five colours from opposite singleton complements -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

variable {A B : X → Prop} {u v h t : X}

theorem fiveWithBlock {C D E : X → Prop} (a : Block M A)
    (c : Independent M C) (f : Independent M D) (g : Independent M E)
    (all : ∀ i, A i ∨ C i ∨ D i ∨ E i) : Colourable M 5 := by
  obtain ⟨l,diff⟩ := splitBlock M a
  have free (d) : Independent M (fun i ↦ A i ∧ l i = d) :=
    fun _ _ h m r ↦ diff _ _ h.1 m.1 r (h.2.trans m.2.symm)
  apply fiveClasses (free 0) (free 1) c f g
  intro i
  rcases all i with m|m
  · have alt : l i = 0 ∨ l i = 1 := by omega
    tauto
  exact .inr (.inr m)

include k cov cut ind apart disj wy hz lx

/-- For a lower active block C, if its complement misses the sign
opposite to d, that complement can share a colour with the upper
singleton class of type d. -/
theorem shareSingle {C : X → Prop} (r : Red d) (a : SignedCover M L H W b d A)
    (f : Active M H L W (7 - b) C)
    (miss : ∀ v, L v → ¬ C v → ¬ Returns M L W b (3 - d) v) :
    Independent M (fun i ↦ (H i ∧ ¬ A i) ∨ (L i ∧ ¬ C i)) := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s v) (l : L s) (g : H v) (e : M.L s v = 7 - b) :=
    cut v s g l ((flip M (br k) e).trans (bd k))
  have no (i j) (h : H i ∧ ¬ A i) (l : L j ∧ ¬ C j) (e : Red (M.L i j)) : False := by
    have eq := (a.sign i h.1 h.2).eq r e
      ((upperIff (br k) swap rc ind disj apart wy lx h.1 l.1 e).mp (f.core j l.1 l.2))
    have ret := (upperIff k cov cut ind apart disj wy hz l.1 h.1
      (reverseRed M e)).mp (a.core i h.1 h.2)
    exact miss j l.1 l.2 (by rwa [rev r eq] at ret)
  intro i j u v e
  rcases u with m|m <;> rcases v with n|n
  · exact a.free i j m n e
  · exact no i j m n e
  · exact no j i n m (reverseRed M e)
  exact f.free i j m n e

theorem fiveOfOpposite (small : AllSmall M L H W b) (low : AllSmall M H L W (7 - b))
    (r : Red d) (a : SignedCover M L H W b d A)
    (c : SignedCover M L H W b (3 - d) B) : Colourable M 5 := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s v) (l : L s) (g : H v) (e : M.L s v = 7 - b) :=
    cut v s g l ((flip M (br k) e).trans (bd k))
  obtain ⟨C,f,put⟩ := activeCover (br k) swap rc ind disj apart wy lx hz
    (residueIndependent k cov cut ind r a c)
    (fun _ m ↦ residueBoth k cov cut ind apart disj wy hz lx r a c small low m)
  have cover (i) : C i ∨ W i ∨ (H i ∧ ¬ A i) ∨ (H i ∧ ¬ B i) ∨ (L i ∧ ¬ C i) := by
    apply or_iff_not_imp_left.mpr
    intro n
    rcases cov i with l|h|w
    · exact .inr (.inr (.inr ⟨l,n⟩))
    · have ex := f.exit i n
      have m : ¬ (A i ∧ B i) := fun e ↦ n (put i ⟨h,e.1,e.2,ex⟩)
      tauto
    exact .inl w
  by_cases miss : ∀ v, L v → ¬ C v → ¬ Returns M L W b (3 - d) v
  · apply fiveWithBlock f.block ind c.free
      (shareSingle k cov cut ind apart disj wy hz lx r a f miss)
    intro i
    have := cover i
    tauto
  push Not at miss
  obtain ⟨u,l,n,ret⟩ := miss
  have other (v) (m : L v) (o : ¬ C v) : ¬ Returns M L W b (3 - (3 - d)) v := by
    rw [rd r]
    intro t
    have s : d ∈ LowSigns M L W (7 - b) u := by
      rw [f.signs u v l n m o]
      exact ⟨r,by rwa [bd k]⟩
    have y := s.2
    rw [bd k] at y
    apply low C f u l n
    rw [bd k]
    exact twoReturns r y (rr r) ret (by unfold Red at r; omega)
  exact fiveWithBlock f.block ind a.free
    (shareSingle k cov cut ind apart disj wy hz lx (rr r) c f other) cover

theorem sameActiveSign {e : ℕ} (six : ExactPalette M 6) (r : Red d) (s : Red e)
    (a : SignedCover M L H W b d A) (c : SignedCover M L H W b e B) : e = d := by
  by_contra ne
  have eq : e = 3 - d := by unfold Red at r s; omega
  obtain ⟨small,low,_⟩ := smallSides k cov cut ind apart disj wy hz lx six
  obtain ⟨f,diff⟩ := fiveOfOpposite k cov cut ind apart disj wy hz lx small low r a (eq ▸ c)
  obtain ⟨_,test⟩ := six.2
  obtain ⟨u,_,v,_,g,m⟩ := test f
  exact diff u v g m

end RACatalog.S0N2.RA79.IndependentCut
