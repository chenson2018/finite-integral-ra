/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FullIsolated

/-! # Both returning signs force nonrecurrence -/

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

/-- In the presence of a recurrent full lower point, a path
from the signed complement through two points of the block
has a middle vertex with both signs returning. -/
theorem fullMiddle (lp : Core M L W (7 - b) p) (tp : Both M L W b p)
    (r : Red d) (a : SignedCover M L H W b d A)
    (hj : H j) (ret : Returns M H W (7 - b) (3 - d) j)
    (jt : M.L j t = 3 - d) (at' : A t) : Both M H W (7 - b) j := by
  have good : Returns M H W (7 - b) d j := by
    by_contra miss
    obtain ⟨s,ws,rule⟩ := missingAbove (br k) (L := H) (H := L)
      (fun v ↦ by have := cov v; tauto)
      (fun u v m g e ↦ cut v u g m ((flip M (br k) e).trans (bd k)))
      ind disj apart wy lx hj r miss
    obtain ⟨w,ww,top,pw,_⟩ := lp.2 {s}
    obtain ⟨v,jv,wv⟩ := bracket M r (br k) (show j ≠ w from fun eq ↦ disj j hj (eq.symm ▸ ww))
    have hv := rule w ww ((top s (by simp)).resolve_left (ind _ _ ws ww)) v jv wv
    have vp : Red (M.L v p) := by_contra fun n ↦ cut v p hv lp.1
      ((flip M (br k) (step M (br k) pw wv (fun m ↦ n (reverseRed M m)))).trans (bd k))
    have bv := (fullContact k cov cut ind apart disj wy hz lx six lp tp hv vp).2
    have av : A v := by_contra fun n ↦ (a.sign v hv n).2.2.2 bv
    exact BlockPath a.block (rr r) (rev r jv) jt av (a.inside r hj ret) at'
  exact twoReturns r good (rr r) ret (by unfold Red at r; omega)

/-- Choose a path from the signed complement. Its middle vertex
does not recur because its contact with a lower singleton uses
the missing sign there. -/
theorem signedPathOutside (r : Red d) (a : SignedCover M L H W b d A)
    (hi : H i) (ni : ¬ A i) :
    ∃ j t, Outside M H W b j ∧ H t ∧ M.L i j = 3 - d ∧ M.L j t = 3 - d ∧
      Returns M H W (7 - b) (3 - d) j ∧ A t := by
  obtain ⟨j,t,hj,ht,ij,jt,ret,m,p,l,ip,jp⟩ := a.path k cov cut ind apart disj wy lx r hi ni
  have s := singleContact k cov cut ind apart disj wy hz lx six r (a.sign i hi ni) l ip
  refine ⟨j,t,⟨hj,?_⟩,ht,ij,jt,ret,m⟩
  intro rep
  have pi := (rev (rr r) jp).trans (rd r)
  have f := (upperIff k cov cut ind apart disj wy hz l hj
    (show Red (M.L p j) from pi.symm ▸ r)).mp rep
  rw [pi] at f
  have := s.eq (rr r) r (by rwa [bd k])
  unfold Red at r
  omega

/-- A recurrent upper point with both signs would yield a lower
one across a sufficiently late separator point. The path from
the signed complement cannot be entirely red to that separator
point, but each of its three vertices is forced to be red. -/
theorem noFullCore (hh : Core M H W b h) : ¬ Both M H W (7 - b) h := by
  classical
  intro both
  obtain ⟨A,f,i,ni,d,r,g⟩ := sixNeedsSingle k cov cut ind apart disj wy hz lx six
  have a := f.signed r g ni
  obtain ⟨j,t,m,ht,ij,jt,ret,at'⟩ :=
    signedPathOutside k cov cut ind apart disj wy hz lx six r a g.1 ni
  obtain ⟨G,test⟩ := eventuallyBoth k cov cut ind apart disj wy hz lx
    (i := h) fun B c ↦
      by_contra fun n ↦ sixSmall k cov cut ind apart disj wy hz lx six B c h hh.1 n both
  obtain ⟨F,ex⟩ := lateExit k cov cut ind apart disj wy hz lx
  obtain ⟨s,ws,rule⟩ : FinalRed M W b j :=
    by_contra fun e ↦ m.2 ((recurrence k cov cut ind apart disj lx wy hz j).mpr e)
  obtain ⟨w,ww,top,hw,_⟩ := hh.2 (insert s (insert i (insert t (G ∪ F))))
  obtain ⟨p,l,wp,exit⟩ := ex w ww (fun _ v ↦ top _ (by simp [v]))
  have tp := test w ww (fun _ v ↦ top _ (by simp [v])) hw p l wp exit
  have hp : Red (M.L h p) := by_contra fun n ↦ cut h p hh.1 l (step M k hw wp n)
  have lp : Core M L W (7 - b) p := by
    have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
    have rc (u v) (e : L u) (c : H v) (o : M.L u v = 7 - b) :=
      cut v u c e ((flip M (br k) o).trans (bd k))
    exact ⟨l,(upperIff (br k) swap rc ind disj apart wy lx hh.1 l hp).mpr (both _ hp)⟩
  have iw := (top i (by simp)).resolve_right fun e ↦ g.2.2.2
    (fullContact k cov cut ind apart disj wy hz lx six lp tp g.1
      (by_contra fun n ↦ cut i p g.1 l (step M k e wp n))).2
  have jw := rule w ww ((top s (by simp)).resolve_left (ind _ _ ws ww))
  have tw := (top t (by simp)).resolve_left fun e ↦
    BlockPath (neighbourhood M w) (rr r) ij jt iw jw e
  have edge : Red (M.L t p) := by_contra fun n ↦ cut t p ht l (step M k tw wp n)
  have bt := (fullContact k cov cut ind apart disj wy hz lx six lp tp ht edge).2
  have bj := fullMiddle k cov cut ind apart disj wy hz lx six lp tp r a m.1 ret jt at'
  exact fullIsolated k cov cut ind apart disj wy hz lx six l tp ht bt m.1 bj edge
    (reverseRed M (jt.symm ▸ rr r))

end RACatalog.S0N2.RA79.IndependentCut
