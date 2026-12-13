/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FixedFive

/-! # The two possible active complements -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

variable {A B : X → Prop} {u v h t : X}

include k cov cut ind apart disj wy hz lx

/-- The singleton complement is fixed unless another active
complement consists exactly of the recurrent empty type. -/
theorem fixedOrBlank (six : ExactPalette M 6) (r : Red d) (a : SignedCover M L H W b d A) :
    FixedClass M L H W b (fun i ↦ H i ∧ ¬ A i) ∨
    ∃ B, Active M L H W b B ∧ ∀ i, H i → (¬ B i ↔ Blank M H W b i) := by
  apply or_iff_not_imp_right.mpr
  intro no
  refine ⟨a.free,fun _ m ↦ ⟨m.1,a.core _ m.1 m.2⟩,?_⟩
  intro B f i h
  rcases signedOrBlank (sixSmall k cov cut ind apart disj wy hz lx six) f with empty|⟨e,s,c⟩
  · exact (no ⟨B,f,fun _ m ↦ blankClass k cov cut ind apart disj wy hz lx f empty m⟩).elim
  have eq := sameActiveSign k cov cut ind apart disj wy hz lx six r s a c
  subst e
  exact ⟨fun n ↦ ⟨h,c.unique k cov cut ind apart disj wy lx r a h n⟩,
    fun m ↦ a.unique k cov cut ind apart disj wy lx r c h m.2⟩

/-- When the second complement is blank, every lower recurrent
vertex must meet the singleton complement in a six-colouring. -/
theorem fiveOfBlankBeside (r : Red d) (a : SignedCover M L H W b d A)
    (f : Active M L H W b B) (blank : ∀ i, H i → ¬ B i → Blank M H W b i)
    (ep : Core M L W (7 - b) p) (no : ∀ i, H i → ¬ A i → ¬ Red (M.L p i)) :
    Colourable M 5 := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s v) (l : L s) (g : H v) (e : M.L s v = 7 - b) :=
    cut v s g l ((flip M (br k) e).trans (bd k))
  have incl (i) (h : H i) (n : ¬ A i) : B i := by_contra fun m ↦
    (blank i h m).2 d r (a.sign i h n).2.2.1
  have safe (v) (g : Residue M H W b A B v) (j) (h : H j) (m : A j) (o : B j)
      (e : Red (M.L v j)) : False :=
    (residueAvoids k cov cut ind a.block f.block incl g h e).elim (fun n ↦ n m) (fun n ↦ n o)
  have free : Independent M (Residue M H W b A B) :=
    fun v j g m ↦ safe v g j m.1 m.2.1 m.2.2.1
  have full (v) (g : Residue M H W b A B v) : Both M H W (7 - b) v := by
    intro e s
    by_contra bad
    have miss : ¬ Returns M H W (7 - b) e v := bad
    obtain ⟨t,wt,rule⟩ := missingAbove (br k) swap rc ind disj apart wy lx g.1 s miss
    obtain ⟨w,ww,top,pw,_⟩ := ep.2 {t}
    obtain ⟨j,vj,wj⟩ := bracket M s (br k) (show v ≠ w from
      fun eq ↦ disj v g.1 (eq.symm ▸ ww))
    have h := rule w ww ((top t (by simp)).resolve_left (ind _ _ wt ww)) j vj wj
    have pj : Red (M.L p j) := by_contra fun n ↦ rc p j ep.1 h (step M (br k) pw wj n)
    exact safe v g j h (by_contra fun n ↦ no j h n pj)
      (by_contra fun o ↦ blankCross k cov cut ind apart disj wy lx (blank j h o) ep pj)
      (vj.symm ▸ s)
  obtain ⟨C,c,put⟩ := activeCover (br k) swap rc ind disj apart wy lx hz free full
  have cross (i j) (m : H i ∧ ¬ B i) (n : L j ∧ ¬ C j) :=
    blankCross k cov cut ind apart disj wy lx (blank i m.1 m.2) ⟨n.1,c.core j n.1 n.2⟩
  have share : Independent M (fun i ↦ (H i ∧ ¬ B i) ∨ (L i ∧ ¬ C i)) := by
    intro i j m n e
    rcases m with u|u <;> rcases n with v|v
    · exact f.free i j u v e
    · exact cross i j u v (reverseRed M e)
    · exact cross j i v u e
    exact c.free i j u v e
  apply fiveWithBlock c.block ind a.free share
  intro i
  apply or_iff_not_imp_left.mpr
  intro n
  have ex := c.exit i n
  have cannot : ¬ (H i ∧ A i ∧ B i) := fun g ↦ n (put i ⟨g.1,g.2.1,g.2.2,ex⟩)
  have := cov i
  tauto

end RACatalog.S0N2.RA79.IndependentCut
