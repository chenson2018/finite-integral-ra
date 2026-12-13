/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointRecurring

/-! # Transferring a type with both returning signs -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)


/-- A singleton type occurs in the independent complement of a block. -/
def ActiveSingle (M : code.Rep X) (L H W : X → Prop) (b : ℕ) :=
  ∃ A, Active M L H W b A ∧ ∃ i, ¬ A i ∧ ∃ d, Red d ∧ Single M H W b d i

/-- Every independent complement obtained this way has both returning signs. -/
def AllFull (M : code.Rep X) (L H W : X → Prop) (b : ℕ) :=
  ∀ A, Active M L H W b A → ∀ i, H i → ¬ A i → Both M H W (7 - b) i

theorem fullUnlessSingle (none : ¬ ActiveSingle M L H W b)
    (good : ∀ i, ¬ Blank M H W b i) : AllFull M L H W b := by
  intro A a i h n
  by_contra bad
  exact good i ⟨⟨h,a.core i h n⟩,fun d r ret ↦
    none ⟨A,a,i,n,d,r,h,a.core i h n,ret,bad⟩⟩

include k cov cut ind apart disj wy hz lx

/-- Put i in the opposite global block. The path q → p → i forces
one of p and q into its independent complement. If neither singleton
type can occur, this must be q. A blank at the upper end would
supply a nonrecurrent substitute for q. -/
theorem fullAcross {A : X → Prop} (a : Active M L H W b A) (h : H i) (n : ¬ A i)
    (both : Both M H W (7 - b) i) (none : ¬ ActiveSingle M H L W (7 - b)) :
    (∀ j, ¬ Blank M H W b j) ∧
    ∃ B, Active M H L W (7 - b) B ∧ ∃ q, L q ∧ ¬ B q ∧ Both M L W b q := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (u : H t) (e : M.L s t = 7 - b) :=
    cut t s u l ((flip M (br k) e).trans (bd k))
  obtain ⟨B,c,inc⟩ := activeCover (br k) swap rc ind disj apart wy lx hz
    (I := fun j ↦ j = i) (by rintro _ _ rfl rfl; simp [Red,M.L_self]) (by rintro _ rfl; exact both)
  have bi := inc i rfl
  obtain ⟨p,m,bad,r⟩ := a.late h n ∅
  have ret := (upperIff k cov cut ind apart disj wy hz m.1 h r).mp (a.core i h n)
  have put (u) (l : L u) (e : Red (M.L u i)) (no : ¬ B u) : Both M L W b u := by
    have t := (upperIff k cov cut ind apart disj wy hz l h e).mp (a.core i h n)
    by_contra fail
    exact none ⟨B,c,u,no,_,e,l,c.core u l no,by rwa [bd k],by rwa [bd k]⟩
  have bp : B p := by_contra fun v ↦ bad (put p m.1 r v)
  have out (u) (pu : M.L p u = 3 - M.L p i) : ¬ B u := fun bu ↦
    BlockPath c.block r ((rev (rr r) pu).trans (rd r)) rfl bu bp bi
  constructor
  · intro j blank
    have miss : ¬ Returns M L W (7 - (7 - b)) (3 - M.L p i) p := by
      rw [bd k]
      intro f
      apply bad
      intro d s
      have alt : d = M.L p i ∨ d = 3 - M.L p i := by unfold Red at r s; omega
      rcases alt with e|e
      · rw [e]; exact ret
      rw [e]; exact f
    obtain ⟨v,u,pv⟩ := missingOfBlank (br k) swap rc ind disj apart wy lx hz
      (by rw [bd k]; exact blank) m.1 (rr r) miss
    exact u.2 (c.core v u.1 (out v pv))
  obtain ⟨q,g,pq,e⟩ := turnSign k cov cut ind apart disj wy hz m.1 r ret bad {i} ∅
  have qi := e i (by simp) h rfl
  exact ⟨B,c,q,g.1,out q pq,put q g.1 (qi.symm ▸ rr r) (out q pq)⟩

end RACatalog.S0N2.RA79.IndependentCut
