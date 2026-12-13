/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointOpposite

/-! # Simultaneous recurrence of singleton types -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)
  (few : ¬ OftenBetween M L W b (Both M L W b))
  (revFew : ¬ OftenBetween M H W (7 - b) (Both M H W (7 - b)))

theorem Repeat.right (h : Repeat M W b i j) : Repeat M W b j j := by
  intro G
  obtain ⟨w,m,e,_,v⟩ := h G
  exact ⟨w,m,e,v,v⟩

theorem notJoint {q : X} (h : ¬ Repeat M W b j j) : ¬ Repeat M W b q j :=
  fun t ↦ h t.right

theorem BlockPath {A : X → Prop} {u v t} (h : Block M A)
    (r : Red d) (uv : M.L u v = d) (vt : M.L v t = d) (a : A u) (c : A v) (e : A t) :
    False := by
  obtain ⟨l,s,n⟩ := h _ c
  have := n u a
  have := n t e
  have := rev r uv
  unfold Red at r s
  omega

include k cov cut ind apart disj wy hz lx few

theorem sameSingle (r : Red d) (a : Single M H W b d i)
    (h : H j) (joint : Repeat M W b i j) : Single M H W b d j := by
  have eq := (jointType k cov cut ind apart disj wy hz lx few a.1 h joint).2
  have m : d ∈ LowSigns M H W b j := by rw [← eq]; exact ⟨r,a.2.2.1⟩
  refine ⟨h,joint.right,m.2,fun all ↦ a.2.2.2 fun e s ↦ ?_⟩
  have n : e ∈ LowSigns M H W b i := by rw [eq]; exact ⟨s,all e s⟩
  exact n.2

/-- The two other vertices of a path starting at i cannot recur
with any singleton of the same sign. -/
theorem singlePath (r : Red d) (a : Single M H W b d i) :
    ∃ q t, M.L i q = 3-d ∧ M.L q t = 3-d ∧
      ∀ j, Single M H W b d j → ¬ Repeat M W b j q ∧ ¬ Repeat M W b j t := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  obtain ⟨q,⟨hq,_,v,wv,qv⟩,iq,n,w,ww,qw,iw⟩ :=
    otherEndVia k cov cut ind apart disj wy hz lx few a.1 a.2.1 r a.2.2.1 a.2.2.2 ∅
  obtain ⟨t,ht,qt⟩ := bothAtExit M (br k) swap rc ind hq wv qv (rr r)
  refine ⟨q,t,iq,qt,fun j g ↦ ⟨notJoint n,fun e ↦ ?_⟩⟩
  have u := sameSingle k cov cut ind apart disj wy hz lx few r g ht e
  obtain ⟨s,_,ts,o⟩ := otherEnd k cov cut ind apart disj wy hz lx few ht
    u.2.1 r u.2.2.1 u.2.2.2 ∅
  have joint : Repeat M W b i t := by
    by_contra m
    exact BlockPath (outsideJoint a.2.1) (rr r) qt ts (notJoint n) m (notJoint o)
  have h : Together M W b {i,t} := by
    intro F
    obtain ⟨z,wz,top,iz,tz⟩ := joint F
    exact ⟨z,wz,top,by simp [iz,tz]⟩
  obtain ⟨p,⟨lp,⟨l,wl,ex,lp'⟩,_⟩,_,m,_⟩ :=
    jointSigns k cov cut ind apart disj wy hz lx few (Finset.insert_nonempty i {t})
      (by simp [a.1,ht]) h (rr r) {w}
  have pi := m i (by simp)
  have pt := m t (by simp)
  have wl' := (ex _ (by simp)).resolve_left (ind _ _ ww wl)
  have wp := step M k wl' lp' (comparable M r iw ((rev (rr r) pi).trans (rd r)))
  exact cut _ _ hq lp (step M k qw wp
    (comparable M r ((rev (rr r) qt).trans (rd r)) ((rev (rr r) pt).trans (rd r))))

theorem singleJoint (r : Red d) (a : Single M H W b d i) (g : Single M H W b d j) :
    Repeat M W b i j := by
  obtain ⟨q,t,jq,qt,no⟩ := singlePath k cov cut ind apart disj wy hz lx few r g
  obtain ⟨n,m⟩ := no i a
  by_contra f
  exact BlockPath (outsideJoint a.2.1) (rr r) jq qt f n m

theorem singleIndependent (r : Red d) : Independent M (Single M H W b d) := by
  intro i j a g
  exact (jointType k cov cut ind apart disj wy hz lx few a.1 g.1
    (singleJoint k cov cut ind apart disj wy hz lx few r a g)).1

end RACatalog.S0N2.RA79.IndependentCut
