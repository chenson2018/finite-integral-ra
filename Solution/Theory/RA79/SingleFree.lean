/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SingleParts

/-! # Independence of all singletons of the chosen sign -/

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

omit six hz in
/-- A common lower neighbour sees the same sign at two singletons
of the same type and opposite signs at two of opposite types. -/
theorem signAgreement {e : ℕ} (r : Red d) (s : Red e)
    (a : Single M H W b d i) (c : Single M H W b e j)
    (l : L p) (ip : Red (M.L i p)) (jp : Red (M.L j p)) :
    (M.L i p = M.L j p ↔ d = e) := by
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (u v) (m : L u) (g : H v) (o : M.L u v = 7 - b) :=
    cut v u g m ((flip M (br k) o).trans (bd k))
  have fi := upperIff (br k) swap rc ind disj apart wy lx a.1 l ip
  have fj := upperIff (br k) swap rc ind disj apart wy lx c.1 l jp
  by_cases rep : Repeat M W (7 - b) p p
  · rw [a.eq r ip (fi.mp rep),c.eq s jp (fj.mp rep)]
  have ne : M.L i p ≠ d := fun h ↦ rep (fi.mpr (by rw [h]; exact a.2.2.1))
  have ne' : M.L j p ≠ e := fun h ↦ rep (fj.mpr (by rw [h]; exact c.2.2.1))
  unfold Red at r s ip jp
  omega

omit six in
theorem sharedContact (hi : H i) (hj : H j) (rep : Repeat M W b i j) :
    ∃ p, L p ∧ Red (M.L i p) ∧ Red (M.L j p) := by
  obtain ⟨G,test⟩ := lateExit k cov cut ind apart disj wy hz lx
  obtain ⟨w,ww,top,iw,jw⟩ := rep G
  obtain ⟨p,l,wp,_⟩ := test w ww top
  exact ⟨p,l,by_contra fun n ↦ cut i p hi l (step M k iw wp n),
    by_contra fun n ↦ cut j p hj l (step M k jw wp n)⟩

variable (r : Red d) (a : SignedCover M L H W b d A)
include r a

/-- A singleton outside the chosen class belongs to every active block. -/
theorem singleInside {e : ℕ} (s : Red e) (m : Single M H W b e i) (ai : A i)
    (B : X → Prop) (c : Active M L H W b B) : B i := by
  by_contra n
  have f := c.signed s m n
  have eq := sameActiveSign k cov cut ind apart disj wy hz lx six r s a f
  subst e
  exact f.unique k cov cut ind apart disj wy lx r a m.1 n ai

/-- Two opposite types inside the block cannot recur together.
A common contact would give a directed path in a second block. -/
theorem separateSingles (m : Single M H W b d i) (ai : A i)
    (n : Single M H W b (3 - d) j) (aj : A j) : ¬ Repeat M W b i j := by
  classical
  intro rep
  obtain ⟨p,l,ip,jp⟩ := sharedContact k cov cut ind apart disj wy hz lx m.1 n.1 rep
  have diff : M.L i p ≠ M.L j p := fun eq ↦ by
    have := (signAgreement k cov cut ind apart disj wy lx r (rr r) m n l ip jp).mp eq
    unfold Red at r
    omega
  have pi := reverseRed M ip
  have pj := reverseRed M jp
  have t := (upperIff k cov cut ind apart disj wy hz l m.1 pi).mp m.2.1
  have u := (upperIff k cov cut ind apart disj wy hz l n.1 pj).mp n.2.1
  have eq : M.L p j = M.L i p := by have := rev jp rfl; unfold Red at ip jp; omega
  have both := twoReturns pi t pj u (by have := rev ip rfl; unfold Red at ip; omega)
  obtain ⟨B,c,put⟩ := activeCover k cov cut ind apart disj wy hz lx
    (I := fun v ↦ v = p) (by rintro _ _ rfl rfl; simp [Red,M.L_self]) (by rintro _ rfl; exact both)
  exact BlockPath c.block ip rfl eq
    (singleInside k cov cut ind apart disj wy hz lx six r a r m ai B c) (put p rfl)
    (singleInside k cov cut ind apart disj wy hz lx six r a (rr r) n aj B c)

variable (reg : RegularSide M H W b A)
include reg

theorem regularJoint (m : Single M H W b d i) (ai : A i)
    (hj : H j) (nj : ¬ A j) : Repeat M W b i j := by
  obtain ⟨q,t,o,h,jq,qt,ret,at'⟩ :=
    signedPathOutside k cov cut ind apart disj wy hz lx six r a hj nj
  have nt : ¬ Repeat M W b i t := by
    intro rep
    have core : Core M H W b t := ⟨h,rep.right⟩
    have back := reg t core at' q o.1 (a.inside r o.1 ret) d r ((rev (rr r) qt).trans (rd r))
    have n : Single M H W b (3 - d) t :=
      ⟨h,rep.right,back,noFullCore k cov cut ind apart disj wy hz lx six core⟩
    exact separateSingles k cov cut ind apart disj wy hz lx six r a m ai n at' rep
  by_contra bad
  exact BlockPath (outsideJoint m.2.1) (rr r) jq qt bad (notJoint o.2) nt

theorem regularFree : Independent M (Single M H W b d) := by
  have cross (i j) (m : Single M H W b d i) (ai : A i) (n : Single M H W b d j) (nj : ¬ A j)
      (e : Red (M.L i j)) : False := by
    have rep := regularJoint k cov cut ind apart disj wy hz lx six r a reg m ai n.1 nj
    obtain ⟨p,l,ip,jp⟩ := sharedContact k cov cut ind apart disj wy hz lx m.1 n.1 rep
    exact sameRed M ip ((signAgreement k cov cut ind apart disj wy lx r r m n l ip jp).mpr rfl) e
  intro i j m n e
  by_cases ai : A i
  · by_cases aj : A j
    · have f := m.eq r (rr e) (reg i ⟨m.1,m.2.1⟩ ai j n.1 aj _ e rfl)
      have g := n.eq r (rr (reverseRed M e))
        (reg j ⟨n.1,n.2.1⟩ aj i m.1 ai _ (reverseRed M e) rfl)
      have := rev e rfl
      unfold Red at e
      omega
    exact cross i j m ai n aj e
  by_cases aj : A j
  · exact cross j i n aj m ai (reverseRed M e)
  exact a.free i j ⟨m.1,ai⟩ ⟨n.1,aj⟩ e

end RACatalog.S0N2.RA79.IndependentCut
