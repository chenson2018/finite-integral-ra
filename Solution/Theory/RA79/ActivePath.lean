/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ActivePair

/-! # Paths ending at a recurrent singleton -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)


structure Paired (M : code.Rep X) (L H W : X → Prop) (b : ℕ) (A B : X → Prop) : Prop where
  upper : AllFull M L H W b
  a : Active M L H W b A
  c : Active M H L W (7 - b) B
  cover : ∀ i, H i → ¬ A i → B i
  inside : ∀ u, L u → Both M L W b u → B u

variable {A B : X → Prop} (pair : Paired M L H W b A B)

theorem twoReturns {e : ℕ} (r : Red d)
    (ret : Returns M L W b d p) (s : Red e) (other : Returns M L W b e p)
    (ne : e ≠ d) : Both M L W b p := by
  intro f t
  have alt : f = d ∨ f = e := by unfold Red at r s t; omega
  rcases alt with rfl|rfl
  · exact ret
  exact other

include k cov cut ind apart disj wy hz lx pair

/-- With u → j as in the hypotheses there is no path h → t → u
starting at an upper point missing a sign. All arrows may be reversed. -/
theorem Paired.noPath {u h t : X} (r : Red d) (a : Single M L W (7 - b) d u)
    (hj : H j) (bj : Both M H W (7 - b) j) (inc : B j) (uj : M.L u j = d)
    (hh : H h) (bad : ¬ Both M H W (7 - b) h) (low : H t)
    (ht : M.L h t = d) (tu : M.L t u = d) : False := by
  classical
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (s v) (l : L s) (g : H v) (e : M.L s v = 7 - b) :=
    cut v s g l ((flip M (br k) e).trans (bd k))
  have ut := rev r tu
  have ru := a.2.2.1
  have nu := a.2.2.2
  rw [bd k] at ru nu
  have nt : ¬ Repeat M W b t t := by
    intro rep
    have ret := (upperIff k cov cut ind apart disj wy hz a.1 low
      (reverseRed M (tu.symm ▸ r))).mp rep
    rw [ut] at ret
    exact nu (twoReturns r ru (rr r) ret (by unfold Red at r; omega))
  have ah : A h := by_contra fun n ↦ bad (pair.upper A pair.a h hh n)
  have at' : A t := by_contra fun n ↦ nt (pair.a.core t low n)
  have notRet := nt
  unfold Repeat at nt
  push Not at nt
  obtain ⟨F,never⟩ := nt
  have get (G : Finset X) : ∃ w q, W w ∧ Extreme M G b w ∧ M.L h w = b ∧
      L q ∧ M.L w q = b ∧ M.L j q = d := by
    obtain ⟨q,m,_,⟨w,ww,top,wq,uw⟩,hit⟩ :=
      turnSignOver k cov cut ind apart disj wy hz a.1 r ru nu {j} (insert h (insert t (F ∪ G)))
    have tw := (top t (by simp)).resolve_right fun e ↦
      never _ ww (fun _ f ↦ top _ (by simp [f])) e e
    have wt := (rev (rr r) (cyc r tu tw (uw.symm ▸ r)).1).trans (rd r)
    have hw := (top h (by simp)).resolve_left (sameRed M (ht.symm ▸ r) (ht.trans wt.symm))
    exact ⟨w,q,ww,fun _ e ↦ top _ (by simp [e]),hw,m.1,wq,
      (rev (rr r) (hit j (by simp) hj uj)).trans (rd r)⟩
  have rep : Repeat M W b h h := by
    intro G
    obtain ⟨w,_,m,e,g,_⟩ := get G
    exact ⟨w,m,e,g,g⟩
  obtain ⟨w,q,_,_,hw,l,wq,jq⟩ := get ∅
  have rq := (upperIff (br k) swap rc ind disj apart wy lx hj l
    (show Red (M.L j q) from jq.symm ▸ r)).mpr (bj _ (jq.symm ▸ r))
  have hq : Red (M.L h q) := by_contra fun n ↦ cut _ _ hh l (step M k hw wq n)
  have rj := (upperIff k cov cut ind apart disj wy hz a.1 hj
    (show Red (M.L u j) from uj.symm ▸ r)).mpr (by rw [uj]; exact ru)
  have ret (v) (g : H v) (e : M.L v q = d) (c : Repeat M W b v v) :
      Returns M L W b (3-d) q := by
    have f := (upperIff k cov cut ind apart disj wy hz l g (reverseRed M (e.symm ▸ r))).mp c
    rwa [rev r e] at f
  have both (v) (g : H v) (e : M.L q v = d) (c : Repeat M W b v v) : Both M L W b q := by
    have f := (upperIff k cov cut ind apart disj wy hz l g
      (show Red (M.L q v) from e.symm ▸ r)).mp c
    rw [e] at f
    exact twoReturns r f (rr r) (ret j hj jq rj) (by unfold Red at r; omega)
  have eq : M.L h q = d := by
    by_contra n
    have qh : M.L q h = d := by have := rev hq rfl; unfold Red at r hq; omega
    obtain ⟨C,g,put⟩ := activeCover k cov cut ind apart disj wy hz lx
      (I := fun v ↦ v = q) (by rintro _ _ rfl rfl; simp [Red,M.L_self])
      (by rintro _ rfl; exact both h hh qh rep)
    exact BlockPath g.block r qh ht (put q rfl)
      (by_contra fun o ↦ bad (pair.upper C g h hh o))
      (by_contra fun o ↦ notRet (g.core t low o))
  have rh := (upperIff (br k) swap rc ind disj apart wy lx hh l hq).mp rq
  rw [eq] at rh
  obtain ⟨s,m,hs,hit⟩ := turnSign (br k) swap rc ind disj apart wy lx hh r rh bad {q} ∅
  have qs := (rev (rr r) (hit q (by simp) l eq)).trans (rd r)
  have out : ¬ A s := fun e ↦ BlockPath pair.a.block r ((rev (rr r) hs).trans (rd r)) ht e ah at'
  exact BlockPath pair.c.block r jq qs inc
    (pair.inside q l (both s m.1 qs (pair.a.core s m.1 out))) (pair.cover s m.1 out)

end RACatalog.S0N2.RA79.IndependentCut
