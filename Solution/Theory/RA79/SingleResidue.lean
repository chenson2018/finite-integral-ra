/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SingleForce

/-! # Two singleton complements with opposite signs -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

variable {A B : X → Prop} {u v h t : X}

/-- Points outside both independent complements with a blue
predecessor in the separator. -/
def Residue (M : code.Rep X) (H W : X → Prop) (b : ℕ) (A B : X → Prop) (v : X) :=
  H v ∧ A v ∧ B v ∧ ∃ w, W w ∧ M.L v w = 7 - b

variable (r : Red d) (a : SignedCover M L H W b d A)
    (c : SignedCover M L H W b (3 - d) B)

include r a c

theorem SignedCover.disjoint (h : H i) (n : ¬ A i) : B i := by
  by_contra m
  exact n (a.inside r h (c.sign i h m).2.2.1)

include k cov cut ind

omit r a c in
theorem residueAvoids (m : Block M A) (n : Block M B) (incl : ∀ j, H j → ¬ A j → B j)
    (g : Residue M H W b A B v) (_hi : H i) (e : Red (M.L v i)) :
    ¬ A i ∨ ¬ B i := by
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (s v) (l : L s) (a : H v) (e : M.L s v = 7 - b) :=
    cut v s a l ((flip M (br k) e).trans (bd k))
  obtain ⟨l,va,vb,w,ww,vw⟩ := g
  obtain ⟨j,hj,vj⟩ := bothAtExit M (br k) swap rc ind l ww vw (rr e)
  by_contra! fail
  have jv := (rev (rr e) vj).trans (rd e)
  have nj : ¬ A j := fun t ↦ BlockPath m e jv rfl t va fail.1
  exact BlockPath n e jv rfl (incl j hj nj) vb fail.2

theorem residueHit (g : Residue M H W b A B v) (_hi : H i) (e : Red (M.L v i)) :
    ¬ A i ∨ ¬ B i :=
  residueAvoids k cov cut ind a.block c.block (fun _ h ↦ a.disjoint r c h) g _hi e

theorem residueIndependent : Independent M (Residue M H W b A B) := by
  intro u v g f e
  exact (residueHit k cov cut ind r a c g f.1 e).elim (fun n ↦ n f.2.1) (fun n ↦ n f.2.2.1)

variable (small : AllSmall M L H W b) (low : AllSmall M H L W (7 - b))
include apart disj wy hz lx small low

/-- An edge from a residue point to the first complement rules
out a missing return in the opposite direction. -/
theorem residueReturn {e : ℕ} (red : Red e) (g : Residue M H W b A B v)
    (hi : H i) (n : ¬ A i) (iv : M.L i v = e) : Returns M H W (7 - b) e v := by
  classical
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (s v) (l : L s) (a : H v) (e : M.L s v = 7 - b) :=
    cut v s a l ((flip M (br k) e).trans (bd k))
  by_contra miss
  have bi := a.disjoint r c hi n
  have fi := a.sign i hi n
  obtain ⟨p,m,ip,_⟩ := a.sample i hi n d r ∅ ∅
  have rep := (upperIff (br k) swap rc ind disj apart wy lx hi m.1
    (show Red (M.L i p) from ip.symm ▸ r)).mpr (by rw [ip]; exact fi.2.2.1)
  obtain ⟨s,ws,rule⟩ := missingAbove (br k) swap rc ind disj apart wy lx g.1 red miss
  obtain ⟨w,ww,top,pw,_⟩ := rep {s}
  obtain ⟨j,vj,wj⟩ := bracket M red (br k) (show v ≠ w from
    fun eq ↦ disj v g.1 (eq.symm ▸ ww))
  have hj := rule w ww ((top s (by simp)).resolve_left (ind _ _ ws ww)) j vj wj
  have nj : ¬ B j := fun bj ↦ BlockPath c.block red iv vj bi g.2.2.1 bj
  have pj : Red (M.L p j) := by_contra fun o ↦ rc p j m.1 hj (step M (br k) pw wj o)
  have jp := reverseRed M pj
  have eq := (c.sign j hj nj).eq (rr r) jp
    ((upperIff (br k) swap rc ind disj apart wy lx hj m.1 jp).mp rep)
  have label := (rev (rr r) eq).trans (rd r)
  have f := (upperIff k cov cut ind apart disj wy hz m.1 hj pj).mp (c.core j hj nj)
  have t := (upperIff k cov cut ind apart disj wy hz m.1 hi
    (reverseRed M (ip.symm ▸ r))).mp fi.2.1
  rw [label] at f
  rw [rev r ip] at t
  have all := twoReturns r f (rr r) t (by unfold Red at r; omega)
  obtain ⟨⟨q,hq,bq,qi⟩,C,u,ni,cp⟩ :=
    forceSingle k cov cut ind apart disj wy hz lx small low r fi m.1 all ip
  have bq' : B q := by_contra fun o ↦ small B c.toActive q hq o bq
  have diff : e ≠ d := fun e' ↦ BlockPath c.block r qi (iv.trans e') bq' bi g.2.2.1
  have cv : C v := by_contra fun o ↦ u.free i v ⟨hi,ni⟩ ⟨g.1,o⟩ (iv.symm ▸ red)
  have cj := u.inside r hj (c.sign j hj nj).2.2.1
  have jv : M.L j v = d := by have := rev red vj; unfold Red at r red; omega
  exact BlockPath u.block r label jv cp cj cv

theorem residueBoth (g : Residue M H W b A B v) : Both M H W (7 - b) v := by
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (s v) (l : L s) (a : H v) (e : M.L s v = 7 - b) :=
    cut v s a l ((flip M (br k) e).trans (bd k))
  intro e red
  obtain ⟨w,ww,vw⟩ := g.2.2.2
  obtain ⟨i,h,vi⟩ := bothAtExit M (br k) swap rc ind g.1 ww vw (rr red)
  have iv := (rev (rr red) vi).trans (rd red)
  rcases residueHit k cov cut ind r a c g h (vi.symm ▸ rr red) with n|n
  · exact residueReturn k cov cut ind apart disj wy hz lx r a c small low red g h n iv
  have m : Residue M H W b B A v := ⟨g.1,g.2.2.1,g.2.1,g.2.2.2⟩
  exact residueReturn k cov cut ind apart disj wy hz lx (rr r) c
    (by rw [rd r]; exact a) small low red m h n iv

end RACatalog.S0N2.RA79.IndependentCut
