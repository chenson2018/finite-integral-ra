/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointBlank

/-! # Sharing two colours across the separator -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

/-- An edge of sign d to a nonrecurrent point on the same side,
at a vertex outside the empty type. -/
def Role (M : code.Rep X) (H W : X → Prop) (b d : ℕ) (i : X) :=
  H i ∧ ¬ Blank M H W b i ∧ ∃ u, Outside M H W b u ∧ M.L i u = d

def Isolated (M : code.Rep X) (H W : X → Prop) (b : ℕ) (i : X) :=
  Outside M H W b i ∧ Both M H W (7 - b) i ∧
    ∀ u, Outside M H W b u → ¬ Red (M.L i u)

theorem Outside.notBlank (a : Outside M H W b i) : ¬ Blank M H W b i :=
  fun h ↦ a.2 h.1.2

variable (a : Division M H W b) (c : Division M L W (7 - b))

include a in
theorem Division.first (h : H i) :
    Blank M H W b i ∨ Isolated M H W b i ∨ Role M H W b 1 i ∨ Role M H W b 2 i := by
  by_cases n : Blank M H W b i
  · exact .inl n
  by_cases u : ∃ j, Outside M H W b j ∧ Red (M.L i j)
  · obtain ⟨j,m,e|e⟩ := u
    · exact .inr (.inr (.inl ⟨h,n,j,m,e⟩))
    exact .inr (.inr (.inr ⟨h,n,j,m,e⟩))
  have all : Both M H W (7 - b) i := by
    intro d r
    by_contra miss
    obtain ⟨j,m,e⟩ := a.miss i h d r miss
    exact u ⟨j,m,e.symm ▸ r⟩
  exact .inr (.inl ⟨⟨h,fun g ↦ a.single i ⟨h,g⟩ all⟩,all,fun j m e ↦ u ⟨j,m,e⟩⟩)

include a in
theorem roleAvoid (r : Red d) (h : Role M H W b d i) :
    ∀ j, H j → ¬ Blank M H W b j → M.L i j ≠ 3 - d := by
  obtain ⟨v,m,e⟩ := h.2.2
  obtain ⟨s,t,n⟩ := a.block i ⟨h.1,h.2.1⟩
  have ne : d ≠ s := fun f ↦ n v ⟨m.1,m.notBlank⟩ (e.trans f)
  have eq : 3 - d = s := by unfold Red at *; omega
  exact fun j g u v ↦ n j ⟨g,u⟩ (v.trans eq)

include a in
theorem roleReturn (r : Red d) (h : Role M H W b d i) :
    Returns M H W (7 - b) (3 - d) i := by
  by_contra n
  obtain ⟨v,m,e⟩ := a.miss i h.1 _ (rr r) n
  exact roleAvoid a r h v m.1 m.notBlank e

include a in
theorem roleIndependent (r : Red d) : Independent M (Role M H W b d) := by
  intro i j h g e
  have u := roleAvoid a r h j g.1 g.2.1
  have v := roleAvoid a r g i h.1 h.2.1
  have := rev e rfl
  unfold Red at r e
  omega

include k cov cut ind apart disj wy hz lx a c

/-- At a hypothetical monochromatic crossing edge i → p of sign d,
the return opposite d at p forces i recurrent. The return at i then
makes p nonrecurrent, and puts i and p in a common signed neighbourhood. -/
theorem roleCross (r : Red d) (h : Role M H W b d i) (g : Role M L W (7 - b) d p)
    (ip : M.L i p = d) : False := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  have pi := rev r ip
  have ri := roleReturn a r h
  have rp := roleReturn c r g
  rw [bd k] at rp
  have rep := (upperIff k cov cut ind apart disj wy hz g.1 h.1
    (show Red (M.L p i) from pi.symm ▸ rr r)).mpr (by rw [pi]; exact rp)
  have np : ¬ Repeat M W (7 - b) p p := by
    intro f
    have t := (upperIff (br k) swap rc ind disj apart wy lx h.1 g.1
      (show Red (M.L i p) from ip.symm ▸ r)).mp f
    rw [ip] at t
    apply a.single i ⟨h.1,rep⟩
    intro s u
    have eq : s = d ∨ s = 3 - d := by unfold Red at r u; omega
    rcases eq with e|e
    · rw [e]; exact t
    rw [e]; exact ri
  obtain ⟨q,m,pq⟩ := g.2.2
  have final (u) (n : ¬ Repeat M W (7 - b) u u) : FinalRed M W (7 - b) u :=
    by_contra fun e ↦ n ((recurrence (br k) swap rc ind disj apart hz wy lx u).mpr e)
  obtain ⟨s,ws,o⟩ := final p np
  obtain ⟨t,wt,f⟩ := final q m.2
  obtain ⟨u,_,iu,tail⟩ := ri
  obtain ⟨w,iw,hi⟩ := extreme M (rr r) (br k) i {s,t,u}
  have ww := (tail _ iw ((hi _ (by simp)).resolve_left (comparable M (rr r) iu iw))).1
  have pw := o _ ww ((hi _ (by simp)).resolve_left (ind _ _ ws ww))
  have qw := f _ ww ((hi _ (by simp)).resolve_left (ind _ _ wt ww))
  exact sameRed M (iw.symm ▸ rr r) (iw.trans (cyc r pq pw qw).1.symm) (ip.symm ▸ r)

theorem sharedRole (r : Red d) :
    Independent M (fun u ↦ Role M H W b d u ∨ Role M L W (7 - b) d u) := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  have cross (i p) (h : Role M H W b d i) (g : Role M L W (7 - b) d p)
      (e : Red (M.L i p)) : False := by
    by_cases ip : M.L i p = d
    · exact roleCross k cov cut ind apart disj wy hz lx a c r h g ip
    have pi : M.L p i = d := by have := rev e rfl; unfold Red at e r; omega
    exact roleCross (br k) swap rc ind disj apart wy lx hz c (by rw [bd k]; exact a) r g
      (by rw [bd k]; exact h) pi
  intro i j h g e
  rcases h with h|h <;> rcases g with g|g
  · exact roleIndependent a r i j h g e
  · exact cross i j h g e
  · exact cross j i g h (reverseRed M e)
  exact roleIndependent c r i j h g e

end RACatalog.S0N2.RA79.IndependentCut
