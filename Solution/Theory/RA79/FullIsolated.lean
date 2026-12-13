/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SingleTransfer

/-! # Contacts of recurrent points with both signs -/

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

variable (six : ExactPalette M 6)
include six

/-- All upper contacts of a recurrent lower point with both signs
are themselves recurrent with both signs. -/
theorem fullContact (lp : Core M L W (7 - b) p) (tp : Both M L W b p)
    (hi : H i) (ip : Red (M.L i p)) : Core M H W b i ∧ Both M H W (7 - b) i := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (u v) (m : L u) (g : H v) (e : M.L u v = 7 - b) :=
    cut v u g m ((flip M (br k) e).trans (bd k))
  have rep := (upperIff k cov cut ind apart disj wy hz lp.1 hi (reverseRed M ip)).mpr
    (tp _ (reverseRed M ip))
  have ret := (upperIff (br k) swap rc ind disj apart wy lx hi lp.1 ip).mp lp.2
  refine ⟨⟨hi,rep⟩,?_⟩
  by_contra bad
  exact noFullContact k cov cut ind apart disj wy hz lx six ip ⟨hi,rep,ret,bad⟩ lp.1 rfl tp

/-- Splitting an internal edge would yield a late pair omitting p
from a lower block. -/
theorem fullIsolated (lp : L p) (tp : Both M L W b p)
    (hj : H j) (bj : Both M H W (7 - b) j) (hi : H i) (bi : Both M H W (7 - b) i)
    (jp : Red (M.L j p)) (r : Red (M.L j i)) : False := by
  classical
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (u v) (m : L u) (g : H v) (e : M.L u v = 7 - b) :=
    cut v u g m ((flip M (br k) e).trans (bd k))
  obtain ⟨small,low,_⟩ := smallSides k cov cut ind apart disj wy hz lx six
  obtain ⟨A,a,put⟩ := activeCover k cov cut ind apart disj wy hz lx
    (I := fun u ↦ u = p) (by rintro _ _ rfl rfl; simp [Red,M.L_self])
    (by rintro _ rfl; exact tp)
  have eq : M.L j p = M.L j i := by
    by_contra n
    have e : M.L p j = M.L j i := by have := rev jp rfl; unfold Red at jp r; omega
    exact BlockPath a.block r e rfl (put p rfl)
      (by_contra fun m ↦ small A a j hj m bj) (by_contra fun m ↦ small A a i hi m bi)
  obtain ⟨G,test⟩ := eventuallyBoth (br k) swap rc ind disj apart wy lx hz
    (i := p) fun B c ↦ by_contra fun n ↦ low B c p lp n (by rwa [bd k])
  obtain ⟨s,_,js,g⟩ := bj _ r
  obtain ⟨t,_,jt,f⟩ := lateThreshold (br k) G r js g
  obtain ⟨w,v,ww,top,jw,tw,hv,wv,vj,rule⟩ := upperContacts (br k) ind disj r jt
    (fun u ju tu ↦ ⟨(f u ju tu).1,fun q m n ↦ ((f u ju tu).2.2 q m n).1⟩) (insert p (insert i G))
  have ex := ((f w jw tw).2.2 v wv vj).2
  have iv := step M (br k) ((top i (by simp)).resolve_left (comparable M r rfl jw))
    wv (rule i (by simp) bi).1
  have pw := (top p (by simp)).resolve_left (comparable M r eq jw)
  have bv := test w ww (fun _ m ↦ top _ (by simp [m])) pw v hv wv ex
  exact rb (reverseRed M r) (br k) (bothTrans (br k) ind disj bi bv bj iv vj)

end RACatalog.S0N2.RA79.IndependentCut
