/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FullFive

/-! # Uniqueness of a singleton complement -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

variable {A B : X → Prop} {u v h t : X}

/-- The independent complement has the singleton type d. -/
structure SignedCover (M : code.Rep X) (L H W : X → Prop) (b d : ℕ) (A : X → Prop) :
    Prop extends Active M L H W b A where
  sign : ∀ i, H i → ¬ A i → Single M H W b d i

theorem SignedCover.inside (a : SignedCover M L H W b d A) (r : Red d)
    (h : H i) (ret : Returns M H W (7 - b) (3 - d) i) : A i := by
  by_contra n
  have := (a.sign i h n).eq r (rr r) ret
  unfold Red at r
  omega

theorem Active.signed (a : Active M L H W b A) (r : Red d)
    (s : Single M H W b d i) (n : ¬ A i) : SignedCover M L H W b d A :=
  ⟨a,fun _ h m ↦ s.ofCover a.toUniformCover n r h m⟩

variable (r : Red d) (a : SignedCover M L H W b d A)
include k cov cut ind apart disj wy lx r a

/-- Starting in D, turn a recurrent contact to obtain a neighbour
which belongs to every block with complement of type d. -/
theorem SignedCover.turn (h : H i) (n : ¬ A i) :
    ∃ q w, H q ∧ M.L i q = 3 - d ∧ Returns M H W (7 - b) (3 - d) q ∧
      (∃ v, W v ∧ M.L q v = 7 - b) ∧ W w ∧ M.L q w = b ∧ M.L i w = d ∧
      ∃ p, L p ∧ M.L i p = d ∧ M.L q p = 3 - d := by
  classical
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (s v) (l : L s) (g : H v) (e : M.L s v = 7 - b) :=
    cut v s g l ((flip M (br k) e).trans (bd k))
  obtain ⟨p,m,ip,_⟩ := a.sample i h n d r ∅ ∅
  have t := a.sign i h n
  have rep := (upperIff (br k) swap rc ind disj apart wy lx h m.1
    (show Red (M.L i p) from ip.symm ▸ r)).mpr (by rw [ip]; exact t.2.2.1)
  obtain ⟨q,g,iq,⟨w,ww,wq,iw⟩,hit⟩ := turnSignVia (br k) swap rc ind disj apart wy lx
    h r t.2.2.1 t.2.2.2 {p} ∅
  have qp := hit p (by simp) m.1 ip
  have ret := (upperIff (br k) swap rc ind disj apart wy lx g.1 m.1
    (show Red (M.L q p) from qp.symm ▸ rr r)).mp rep
  rw [qp] at ret
  exact ⟨q,w,g.1,iq,ret,g.2.2,ww,(flip M (br k) wq).trans (bd k),iw,p,m.1,ip,qp⟩

theorem SignedCover.path (h : H i) (n : ¬ A i) :
    ∃ q t, H q ∧ H t ∧ M.L i q = 3 - d ∧ M.L q t = 3 - d ∧
      Returns M H W (7 - b) (3 - d) q ∧ A t ∧
      ∃ p, L p ∧ M.L i p = d ∧ M.L q p = 3 - d := by
  classical
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (s v) (l : L s) (g : H v) (e : M.L s v = 7 - b) :=
    cut v s g l ((flip M (br k) e).trans (bd k))
  obtain ⟨q,w,m,iq,ret,⟨v,wv,qv⟩,ww,qw,iw,hit⟩ :=
    a.turn k cov cut ind apart disj wy lx r h n
  obtain ⟨t,g,qt⟩ := bothAtExit M (br k) swap rc ind m wv qv (rr r)
  refine ⟨q,t,m,g,iq,qt,ret,?_,hit⟩
  by_contra out
  obtain ⟨p,⟨l,⟨s,ws,top,sp⟩,_⟩,ip,hit⟩ := a.sample i h n d r {t} {w}
  have tp := hit t (by simp) g out
  have wp := step M k ((top w (by simp)).resolve_left (ind _ _ ww ws)) sp
    (comparable M r iw ip)
  exact cut q p m l (step M k qw wp
    (comparable M r ((rev (rr r) qt).trans (rd r)) tp))

/-- The blocks themselves can vary off H. Their complements in H agree. -/
theorem SignedCover.unique (c : SignedCover M L H W b d B) (h : H i) (n : ¬ A i) :
    ¬ B i := by
  intro bi
  obtain ⟨q,t,hq,ht,iq,qt,ret,at',_⟩ := a.path k cov cut ind apart disj wy lx r h n
  have nt : ¬ B t := fun bt ↦ BlockPath c.block (rr r) iq qt bi (c.inside r hq ret) bt
  obtain ⟨u,_,hu,tu,s,_⟩ := c.turn k cov cut ind apart disj wy lx r ht nt
  exact BlockPath a.block (rr r) qt tu (a.inside r hq ret) at' (a.inside r hu s)

end RACatalog.S0N2.RA79.IndependentCut
