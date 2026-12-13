/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutSigns

/-!
# An order on the centres with two returning signs

Late returns separate each red pair in either direction. Three
families of late returns cannot be pairwise completely red. In
particular at most two pairwise incomparable cuts recur on a sample.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {L H W : X → Prop} {p x y z : X}
  (k : Blue b) (ind : Independent M W) (apart : ∀ q, L q → ¬ W q)

def OftenBetween (M : code.Rep X) (L W : X → Prop) (b : ℕ) (P : X → Prop) :=
  ∀ G : Finset X, ∃ q, Between M L W b G q ∧ P q

include k ind apart

/-- All tested neighbours of one sign precede a single return point.
All tested blue successors with both tails follow it. -/
theorem splitSign {d : ℕ} (r : Red d) (ret : Returns M L W b d p) (F : Finset X) :
    OftenBetween M L W b (fun q ↦ M.L q p = b ∧ ∀ x ∈ F, Both M L W b x →
      (M.L p x = d → M.L x q = b) ∧ (M.L p x = b → M.L q x = b)) := by
  classical
  intro G
  obtain ⟨s,_,ps,a⟩ := ret
  obtain ⟨t,_,pt,e⟩ := lateThreshold k G r ps a
  obtain ⟨h,q,_,hi,ph,th,_,hq,qp,test⟩ := upperContacts k ind apart r pt
    (fun h ph th ↦ ⟨(e h ph th).1,fun q i j ↦ ((e h ph th).2.2 q i j).1⟩) F
  obtain ⟨wh,top,m⟩ := e h ph th
  obtain ⟨l,exit⟩ := m q hq qp
  refine ⟨q,⟨l,⟨h,wh,top,hq⟩,exit⟩,qp,fun x i a ↦ ⟨fun px ↦ ?_,
    fun px ↦ ((test x i a).2 px).1⟩⟩
  exact step M k ((hi x i).resolve_left (comparable M r px ph)) hq (test x i a).1

theorem bothTrans (a : Both M L W b x) (c : Both M L W b y) (e : Both M L W b z)
    (xy : M.L x y = b) (yz : M.L y z = b) : M.L x z = b := by
  classical
  apply step M k xy yz
  intro r
  obtain ⟨q,_,qx,t⟩ := splitSign k ind apart r (a _ r) {y,z} ∅
  exact tri k yz ((t z (by simp) e).1 rfl) ((t y (by simp) c).2 xy)

/-- At a point with one returning sign, points sufficiently far
along the iteration avoid that sign. -/
theorem avoidSign {d : ℕ} (r : Red d) (ret : Returns M L W b d p) :
    ∃ G : Finset X, ∀ q, Between M L W b G q → M.L p q ≠ d := by
  obtain ⟨t,wt,pt,a⟩ := ret
  refine ⟨{t},?_⟩
  rintro q ⟨l,⟨h,wh,hi,hq⟩,_⟩ pq
  have th := (hi t (Finset.mem_singleton_self _)).resolve_left (ind _ _ wt wh)
  exact apart _ l (a q pq (step M k th hq (comparable M r pt pq))).1

variable (cov : ∀ x, L x ∨ H x ∨ W x) (cut : ∀ x y, H x → L y → M.L x y ≠ b)
  (wy : W y) (hz : H z) (nz : y ≠ z)
include cov cut wy hz nz

theorem noThreeFamilies {P Q R : X → Prop} (a : OftenBetween M L W b P)
    (c : OftenBetween M L W b Q) (e : OftenBetween M L W b R)
    (pq : ∀ p q, P p → Q q → Red (M.L p q))
    (pr : ∀ p q, P p → R q → Red (M.L p q))
    (qr : ∀ p q, Q p → R q → Red (M.L p q)) : False := by
  obtain ⟨_,G,_,t⟩ := threeFibres k cov cut ind wy hz nz
  obtain ⟨p,g,u⟩ := a G
  obtain ⟨i,_,hi,rep,l,r,v,wv,pv⟩ := t p g
  obtain ⟨w,ww,top,iw,_⟩ := rep {v}
  obtain ⟨s,ws,ps,big⟩ := fibreTail k cov cut ind hi l r wv pv ww
    ((top _ (Finset.mem_singleton_self _)).resolve_left (ind _ _ wv ww)) iw
  obtain ⟨D,avoid'⟩ := avoidSign k ind apart r
    ⟨s,ws,ps,fun h ph sh ↦ ⟨(big h ph sh).1,fun q m n ↦ ((big h ph sh).2.2 q m n).1⟩⟩
  obtain ⟨q,gq,j⟩ := c D
  obtain ⟨s,gs,o⟩ := e D
  have same {v} (g : Between M L W b D v) (red : Red (M.L p v)) :
      M.L p v = 3 - M.L p i := by
    have := avoid' v g
    unfold Red at r red
    omega
  exact comparable M (rr r) (same gq (pq _ _ u j)) (same gs (pr _ _ u o)) (qr _ _ j o)

end RACatalog.S0N2.RA79.IndependentCut
