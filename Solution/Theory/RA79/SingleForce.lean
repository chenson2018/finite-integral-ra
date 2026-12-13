/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SingleUnique

/-! # Forcing a singleton into an independent complement -/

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

/-- A vertex that lies in every active block has only centres
returning in both signs above sufficiently high separator points
that it precedes. -/
theorem eventuallyBoth (all : ∀ A, Active M L H W b A → A i) :
    ∃ G : Finset X, ∀ w, W w → Extreme M G b w → M.L i w = b →
      ∀ p, L p → M.L w p = b → (∃ v, W v ∧ M.L p v = b) → Both M L W b p := by
  by_contra! bad
  have raw : Samples M L W b (fun _ ↦ False) (fun j ↦ j = i) (fun _ ↦ True) := by
    intro F G
    obtain ⟨w,ww,top,iw,p,l,wp,ex,n⟩ := bad G
    exact ⟨w,p,ww,top,l,wp,ex,n,trivial,fun _ _ m ↦ m.elim,
      fun _ _ e r ↦ rb r k (by rw [e]; exact iw)⟩
  obtain ⟨A,a,_,out,_⟩ := activeRaw k cov cut ind apart disj wy hz lx raw
  exact out i rfl (all A a)

variable (small : AllSmall M L H W b) (low : AllSmall M H L W (7 - b))
include small low

/-- A singleton in H contacting a recurrent centre with both signs in L
belongs to a singleton complement. The block can be required to contain
the lower centre. -/
theorem forceSingle (r : Red d) (s : Single M H W b d i)
    (l : L p) (t : Both M L W b p) (ip : M.L i p = d) :
    (∃ v, H v ∧ Both M H W (7 - b) v ∧ M.L v i = d) ∧
      ∃ A, SignedCover M L H W b d A ∧ ¬ A i ∧ A p := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s v) (l : L s) (g : H v) (e : M.L s v = 7 - b) :=
    cut v s g l ((flip M (br k) e).trans (bd k))
  obtain ⟨G,all⟩ := eventuallyBoth (br k) swap rc ind disj apart wy lx hz
    (i := p) fun B c ↦ by_contra fun n ↦ low B c p l n (by rwa [bd k])
  obtain ⟨v,g,iv,⟨w,ww,top,wv,iw⟩,hit⟩ :=
    turnSignOver (br k) swap rc ind disj apart wy lx s.1 r s.2.2.1 s.2.2.2 {p} (insert p G)
  have pw := (top p (by simp)).resolve_left (comparable M r ip iw)
  have tv := all w ww (fun _ m ↦ top _ (Finset.mem_insert_of_mem m)) pw v g.1 wv g.2.2
  have vi := (rev (rr r) iv).trans (rd r)
  have pv := (rev (rr r) (hit p (by simp) l ip)).trans (rd r)
  obtain ⟨A,a,put⟩ := activeCover k cov cut ind apart disj wy hz lx
    (I := fun x ↦ x = p) (by rintro _ _ rfl rfl; simp [Red,M.L_self]) (by rintro _ rfl; exact t)
  have av : A v := by_contra fun n ↦ small A a v g.1 n tv
  have out : ¬ A i := fun ai ↦ BlockPath a.block r pv vi (put p rfl) av ai
  exact ⟨⟨v,g.1,tv,vi⟩,A,a.signed r s out,out,put p rfl⟩

end RACatalog.S0N2.RA79.IndependentCut
