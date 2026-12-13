/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ActiveSix

/-! # Contacts of a singleton with a centre returning in both signs -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

variable {A B : X → Prop} {u v h t : X}

/-- A singleton with a cross edge in its returning direction
to a point where both signs return. -/
def FullTarget (M : code.Rep X) (L H W : X → Prop) (b d : ℕ) (u : X) :=
  Single M L W (7 - b) d u ∧ ∃ j, H j ∧ Both M H W (7 - b) j ∧ M.L u j = d

/-- One active complement has both signs. A second one misses a sign. -/
structure Mixed (M : code.Rep X) (L H W : X → Prop) (b : ℕ) (A : X → Prop) : Prop where
  a : Active M L H W b A
  full : ∀ i, H i → ¬ A i → Both M H W (7 - b) i
  other : ∃ F, Active M L H W b F ∧ ∀ i, H i → ¬ F i → ¬ Both M H W (7 - b) i

theorem Active.withoutBoth (a : Active M L H W b A) (h : H i) (n : ¬ A i)
    (bad : ¬ Both M H W (7 - b) i) (l : H j) (m : ¬ A j) : ¬ Both M H W (7 - b) j := by
  intro both
  apply bad
  intro d r
  have t : d ∈ LowSigns M H W b i := by rw [a.signs i j h n l m]; exact ⟨r,both d r⟩
  exact t.2

theorem mixedOfNotAll (no : ¬ AllFull M L H W b) (a : Active M L H W b A)
    (full : ∀ i, H i → ¬ A i → Both M H W (7 - b) i) : Mixed M L H W b A := by
  unfold AllFull at no
  push Not at no
  obtain ⟨F,g,i,h,n,t⟩ := no
  exact ⟨a,full,F,g,fun _ l m ↦ g.withoutBoth h n t l m⟩

/-- Choose which way round the simultaneous triangle is read. -/
theorem Active.triangle (a : Active M L H W b A) (hj : H j) (n : ¬ A j) (r : Red d) :
    ∃ u v, L u ∧ L v ∧ M.L j u = d ∧ M.L u v = d ∧ M.L v j = d ∧
      (¬ Both M L W b u ∨ ¬ Both M L W b v) := by
  obtain ⟨p,q,e,s,l,m,bad,pj,jq,qp,_⟩ := a.pairs j hj n ∅ ∅
  by_cases eq : e = d
  · exact ⟨q,p,m.1,l.1,jq.trans eq,qp.trans eq,pj.trans eq,.inr bad⟩
  have f : 3 - e = d := by unfold Red at r s; omega
  exact ⟨p,q,l.1,m.1,(rev s pj).trans f,(rev s qp).trans f,(rev s jq).trans f,.inl bad⟩

include k cov cut ind apart disj wy hz lx

/-- Turn at u with the two upper contacts simultaneously. The
new lower point recurs, which gives both signs at the second contact. -/
theorem FullTarget.all (r : Red d) (g : FullTarget M L H W b d u)
    (hh : H h) (uh : M.L u h = d) : Both M H W (7 - b) h := by
  classical
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (s v) (l : L s) (a : H v) (e : M.L s v = 7 - b) :=
    cut v s a l ((flip M (br k) e).trans (bd k))
  obtain ⟨a,j,hj,bj,uj⟩ := g
  have ru := a.2.2.1
  have nu := a.2.2.2
  rw [bd k] at ru nu
  obtain ⟨q,m,_,f⟩ := turnSign k cov cut ind apart disj wy hz a.1 r ru nu {j,h} ∅
  have jq := (rev (rr r) (f j (by simp) hj uj)).trans (rd r)
  have hq := (rev (rr r) (f h (by simp) hh uh)).trans (rd r)
  have rep := (upperIff (br k) swap rc ind disj apart wy lx hj m.1
    (show Red (M.L j q) from jq.symm ▸ r)).mpr (bj _ (jq.symm ▸ r))
  have t := (upperIff (br k) swap rc ind disj apart wy lx hh m.1
    (show Red (M.L h q) from hq.symm ▸ r)).mp rep
  have s := (upperIff (br k) swap rc ind disj apart wy lx hh a.1
    (reverseRed M (uh.symm ▸ r))).mp a.2.1
  rw [hq] at t
  rw [rev r uh] at s
  exact twoReturns r t (rr r) s (by unfold Red at r; omega)

variable (mix : Mixed M L H W b A)
include mix

theorem Mixed.path (r : Red d) (g : FullTarget M L H W b d u)
    (ah : A h) (ht : M.L h t = d) (lt : H t) (tu : M.L t u = d)
    (ex : ∃ w, W w ∧ M.L t w = 7 - b) :
    Both M H W (7 - b) t ∧ ∃ j, H j ∧ ¬ A j ∧ M.L t j = d := by
  classical
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (s v) (l : L s) (a : H v) (e : M.L s v = 7 - b) :=
    cut v s a l ((flip M (br k) e).trans (bd k))
  have outside (v) (l : H v) (e : M.L v u = d) : ¬ Repeat M W b v v := by
    intro rep
    have s := (upperIff k cov cut ind apart disj wy hz g.1.1 l
      (reverseRed M (e.symm ▸ r))).mp rep
    have eq := g.1.eq r (rr r) (by rw [bd k]; rwa [rev r e] at s)
    unfold Red at r
    omega
  have nt := outside t lt tu
  have at' : A t := by_contra fun n ↦ nt (mix.a.core t lt n)
  obtain ⟨w,ww,tw⟩ := ex
  obtain ⟨j,hj,tj⟩ := bothAtExit M (br k) swap rc ind lt ww tw r
  have n : ¬ A j := fun aj ↦ BlockPath mix.a.block r ht tj ah at' aj
  refine ⟨?_,j,hj,n,tj⟩
  have ret := (upperIff (br k) swap rc ind disj apart wy lx lt g.1.1
    (show Red (M.L t u) from tu.symm ▸ r)).mp g.1.2.1
  rw [tu] at ret
  refine twoReturns r ret (rr r) ?_ (by unfold Red at r; omega)
  by_contra miss
  obtain ⟨s,ws,rule⟩ := missingAbove (br k) swap rc ind disj apart wy lx lt (rr r) miss
  obtain ⟨p,wp,top,up,_⟩ := g.1.2.1 {s}
  obtain ⟨y,ty,py⟩ := bracket M (rr r) (br k) (show t ≠ p from
    fun e ↦ disj t lt (e.symm ▸ wp))
  have hy := rule p wp ((top s (by simp)).resolve_left (ind _ _ ws wp)) y ty py
  obtain ⟨F,f,small⟩ := mix.other
  have ft : F t := by_contra fun o ↦ nt (f.core t lt o)
  have fj : F j := by_contra fun o ↦ small j hj o (mix.full j hj n)
  have ny : ¬ F y := fun fy ↦ BlockPath f.block r ((rev (rr r) ty).trans (rd r)) tj fy ft fj
  have uy : Red (M.L u y) := by_contra fun o ↦ rc _ _ g.1.1 hy (step M (br k) up py o)
  have eq : M.L u y = d := by
    by_contra ne
    have yu : M.L y u = d := by have := rev uy rfl; unfold Red at uy r; omega
    exact outside y hy yu (f.core y hy ny)
  exact small y hy ny (g.all k cov cut ind apart disj wy hz lx r hy eq)

end RACatalog.S0N2.RA79.IndependentCut
