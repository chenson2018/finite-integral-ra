/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SingleOpposite

/-! # Canonical complements and the empty type -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

variable {A B : X → Prop} {u v h t : X}

/-- A complement shared by all active covers of H. -/
structure FixedClass (M : code.Rep X) (L H W : X → Prop) (b : ℕ) (D : X → Prop) : Prop where
  free : Independent M D
  core : ∀ i, D i → Core M H W b i
  eq : ∀ A, Active M L H W b A → ∀ i, H i → (¬ A i ↔ D i)

theorem FixedClass.mem {D : X → Prop} (g : FixedClass M L H W b D)
    (a : Active M L H W b A) (h : H i) (n : ¬ D i) : A i :=
  by_contra fun o ↦ n ((g.eq A a i h).mp o)

theorem signedOrBlank (small : AllSmall M L H W b) (a : Active M L H W b A) :
    (∀ i, H i → ¬ A i → Blank M H W b i) ∨ ∃ d, Red d ∧ SignedCover M L H W b d A := by
  apply or_iff_not_imp_right.mpr
  intro no i h n
  exact ⟨⟨h,a.core i h n⟩,fun d r ret ↦ no ⟨d,r,a.signed r
    ⟨h,a.core i h n,ret,small A a i h n⟩ n⟩⟩

include k cov cut ind apart disj wy hz lx

theorem fixedOfNoBlank (six : ExactPalette M 6) (none : ∀ i, ¬ Blank M H W b i) :
    ∃ D, FixedClass M L H W b D ∧ ∃ d, Red d ∧ ∀ i, D i → Single M H W b d i := by
  have small := sixSmall k cov cut ind apart disj wy hz lx six
  have get {A} (a : Active M L H W b A) : ∃ d, Red d ∧ SignedCover M L H W b d A := by
    obtain ⟨i,h,n⟩ := a.nonempty k cov cut ind disj wy hz
    exact (signedOrBlank small a).resolve_left fun g ↦ none i (g i h n)
  obtain ⟨A,a,_⟩ := activeCover k cov cut ind apart disj wy hz lx
    (I := fun _ ↦ False) (fun _ _ n ↦ n.elim) (fun _ n ↦ n.elim)
  obtain ⟨d,r,g⟩ := get a
  refine ⟨_,⟨a.free,fun _ m ↦ ⟨m.1,a.core _ m.1 m.2⟩,?_⟩,d,r,fun i m ↦ g.sign i m.1 m.2⟩
  intro B c i h
  obtain ⟨e,s,f⟩ := get c
  have eq := sameActiveSign k cov cut ind apart disj wy hz lx six r s g f
  subst e
  exact ⟨fun n ↦ ⟨h,f.unique k cov cut ind apart disj wy lx r g h n⟩,
    fun m ↦ g.unique k cov cut ind apart disj wy lx r f h m.2⟩

/-- A missing sign in H always has a witness outside the empty class. -/
theorem missingNotBlank (h : H i) (r : Red d) (n : ¬ Returns M H W (7 - b) d i) :
    ∃ j, H j ∧ ¬ Blank M H W b j ∧ M.L i j = d := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s v) (l : L s) (g : H v) (e : M.L s v = 7 - b) :=
    cut v s g l ((flip M (br k) e).trans (bd k))
  obtain ⟨p,l,rep⟩ := coreExists (br k) swap rc ind disj apart wy lx hz
  obtain ⟨s,ws,rule⟩ := missingAbove (br k) swap rc ind disj apart wy lx h r n
  obtain ⟨w,ww,top,pw,_⟩ := rep {s}
  obtain ⟨j,ij,wj⟩ := bracket M r (br k) (show i ≠ w from fun eq ↦ disj i h (eq.symm ▸ ww))
  have hj := rule w ww ((top s (by simp)).resolve_left (ind _ _ ws ww)) j ij wj
  exact ⟨j,hj,fun g ↦ rc p j l hj (step M (br k) pw wj
    (blankCross k cov cut ind apart disj wy lx g ⟨l,rep⟩)),ij⟩

theorem blankClass (a : Active M L H W b A) (all : ∀ i, H i → ¬ A i → Blank M H W b i)
    (h : H i) : ¬ A i ↔ Blank M H W b i := by
  refine ⟨all i h,fun m t ↦ ?_⟩
  obtain ⟨d,r,miss⟩ := a.block i t
  obtain ⟨j,g,n,e⟩ := missingNotBlank k cov cut ind apart disj wy hz lx h r (m.2 d r)
  exact miss j (by_contra fun o ↦ n (all j g o)) e

theorem fixedOfNoSingle (six : ExactPalette M 6) (no : ¬ ActiveSingle M L H W b) :
    FixedClass M L H W b (Blank M H W b) := by
  have small := sixSmall k cov cut ind apart disj wy hz lx six
  have eq (A) (a : Active M L H W b A) (i) (h : H i) : ¬ A i ↔ Blank M H W b i :=
    blankClass k cov cut ind apart disj wy hz lx a
      (fun j g n ↦ ⟨⟨g,a.core j g n⟩,fun d r t ↦ no
        ⟨A,a,j,n,d,r,g,a.core j g n,t,small A a j g n⟩⟩) h
  obtain ⟨A,a,_⟩ := activeCover k cov cut ind apart disj wy hz lx
    (I := fun _ ↦ False) (fun _ _ n ↦ n.elim) (fun _ n ↦ n.elim)
  exact ⟨fun i j m n ↦ a.free i j ⟨m.1.1,(eq A a i m.1.1).mpr m⟩
    ⟨n.1.1,(eq A a j n.1.1).mpr n⟩,fun _ m ↦ m.1,eq⟩

end RACatalog.S0N2.RA79.IndependentCut
