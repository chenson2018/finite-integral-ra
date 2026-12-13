/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FullTarget

/-! # Splitting at a full target -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

variable {A B : X → Prop} {u v h t : X}

include k cov cut ind disj apart wy lx

/-- A recurrent lower contact sharing the sign of an upper edge
gives a path through it and two centres missing signs. -/
theorem fullSplit (bj : Both M H W (7 - b) j) (bi : Both M H W (7 - b) i)
    (r : Red (M.L j i)) (lu : Core M L W (7 - b) u) (ju : M.L j u = M.L j i) :
    ∃ v a, H v ∧ ¬ Both M H W (7 - b) v ∧ H a ∧ ¬ Both M H W (7 - b) a ∧
      (∃ w, W w ∧ M.L a w = 7 - b) ∧ Red (M.L a u) ∧ M.L v a = M.L a u := by
  classical
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (s v) (l : L s) (g : H v) (e : M.L s v = 7 - b) :=
    cut v s g l ((flip M (br k) e).trans (bd k))
  obtain ⟨s,_,js,g⟩ := bj _ r
  obtain ⟨t,_,jt,f⟩ := lateThreshold (br k) ∅ r js g
  obtain ⟨w,a,_,top,jw,tw,ha,wa,aj,rule⟩ := upperContacts (br k) ind disj r jt
    (fun v jv tv ↦ ⟨(f v jv tv).1,fun q m n ↦ ((f v jv tv).2.2 q m n).1⟩) {i,u}
  have ex := ((f w jw tw).2.2 a wa aj).2
  have ia := step M (br k) ((top i (by simp)).resolve_left (comparable M r rfl jw))
    wa (rule i (by simp) bi).1
  have na : ¬ Both M H W (7 - b) a := fun e ↦ rb (reverseRed M r) (br k)
    (bothTrans (br k) ind disj bi e bj ia aj)
  have uw := (top u (by simp)).resolve_left (comparable M r ju jw)
  have ua : Red (M.L u a) := by_contra fun n ↦ rc u a lu.1 ha (step M (br k) uw wa n)
  have ar := reverseRed M ua
  have ra := (upperIff (br k) swap rc ind disj apart wy lx ha lu.1 ar).mp lu.2
  obtain ⟨G,no⟩ := avoidSign (br k) ind disj ar ra
  have s' := reverseRed M r
  obtain ⟨v,gv,vi,e⟩ := splitSign (br k) ind disj s' (bi _ s') {j} G
  have jv := (e j (by simp) bj).1 rfl
  have nv : ¬ Both M H W (7 - b) v := fun m ↦ rb r (br k)
    (bothTrans (br k) ind disj bj m bi jv vi)
  refine ⟨v,a,gv.1,nv,ha,na,ex,ar,?_⟩
  have av := diagonal M (br k) aj jv vi ia
  have := no v gv
  have := rev av rfl
  unfold Red at av ar
  omega

variable (mix : Mixed M L H W b A)
include hz mix

/-- If u points to j in its unique returning sign, and j has
both returns, no other centre with both returns can point to j. -/
theorem Mixed.noEdge (r : Red d) (g : FullTarget M L H W b d u)
    (hj : H j) (uj : M.L u j = d) (bi : Both M H W (7 - b) i)
    (ij : M.L i j = d) : False := by
  have bj := g.all k cov cut ind apart disj wy hz lx r hj uj
  have ji := rev r ij
  obtain ⟨v,t,hv,nv,ht,nt,ex,tu,vt⟩ := fullSplit k cov cut ind apart disj wy lx bj bi
    (ji.symm ▸ rr r) ⟨g.1.1,g.1.2.1⟩ ((rev r uj).trans ji.symm)
  by_cases eq : M.L u t = d
  · exact nt (g.all k cov cut ind apart disj wy hz lx r ht eq)
  have e : M.L t u = d := by have := rev tu rfl; unfold Red at r tu; omega
  have av : A v := by_contra fun n ↦ nv (mix.full v hv n)
  exact nt (mix.path k cov cut ind apart disj wy hz lx r g av (vt.trans e) ht e ex).1

/-- A full complement contained in a lower block, with the
lower complement itself full and contained in a third block. -/
theorem Mixed.noEdgeOfThree {C : X → Prop} (b' : Active M H L W (7 - b) B)
    (full : ∀ u, L u → ¬ B u → Both M L W b u)
    (c : Active M L H W b C) (high : ∀ v, H v → ¬ C v → Both M H W (7 - b) v)
    (put : ∀ u, L u → ¬ B u → C u)
    (hj : H j) (n : ¬ A j) (m : B j) (bi : Both M H W (7 - b) i) :
    ¬ Red (M.L j i) := by
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (s v) (l : L s) (g : H v) (e : M.L s v = 7 - b) :=
    cut v s g l ((flip M (br k) e).trans (bd k))
  intro r
  obtain ⟨u,v,l,z,ju,uv,vj,miss⟩ := mix.a.triangle hj n r
  have bj := mix.full j hj n
  have rep := (upperIff (br k) swap rc ind disj apart wy lx hj l
    (show Red (M.L j u) from ju.symm ▸ r)).mpr (bj _ (ju.symm ▸ r))
  by_cases out : ¬ B u
  · obtain ⟨s,t,hs,ns,ht,nt,_,tu,st⟩ :=
      fullSplit k cov cut ind apart disj wy lx bj bi r ⟨l,rep⟩ ju
    exact BlockPath c.block tu st rfl (by_contra fun o ↦ ns (high s hs o))
      (by_contra fun o ↦ nt (high t ht o)) (put u l out)
  have nv : ¬ B v := fun bv ↦ BlockPath b'.block r ju uv m (not_not.mp out) bv
  have nu := miss.resolve_right (not_not.mpr (full v z nv))
  have ret := (upperIff k cov cut ind apart disj wy hz l hj
    (reverseRed M (ju.symm ▸ r))).mp (mix.a.core j hj n)
  have uj := rev r ju
  rw [uj] at ret
  have g : FullTarget M L H W b (3 - M.L j i) u :=
    ⟨⟨l,rep,by rwa [bd k],by rwa [bd k]⟩,j,hj,bj,uj⟩
  exact mix.noEdge k cov cut ind apart disj wy hz lx (rr r) g hj uj bi (rev r rfl)

end RACatalog.S0N2.RA79.IndependentCut
