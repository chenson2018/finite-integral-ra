/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FixedRole

/-! # A singleton class on each side is necessary for six colours -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)


variable {D E : X → Prop}

include k cov cut ind apart disj wy hz lx

/-- Use one fixed vertex in the opposite class to witness every
missing sign off D. -/
theorem FixedClass.witness (a : FixedClass M L H W b D)
    (c : FixedClass M H L W (7 - b) E)
    (no : ∀ i p, D i → E p → ¬ Red (M.L i p)) : Witnessed M L H W b D := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s v) (l : L s) (g : H v) (e : M.L s v = 7 - b) :=
    cut v s g l ((flip M (br k) e).trans (bd k))
  obtain ⟨B,f,_⟩ := activeCover (br k) swap rc ind disj apart wy lx hz
    (I := fun _ ↦ False) (fun _ _ n ↦ n.elim) (fun _ n ↦ n.elim)
  obtain ⟨p,l,n⟩ := f.nonempty (br k) swap rc ind apart wy lx
  have ep := (c.eq B f p l).mp n
  refine ⟨a,fun i h d r miss ↦ ?_⟩
  obtain ⟨s,ws,rule⟩ := missingAbove (br k) swap rc ind disj apart wy lx h r miss
  obtain ⟨w,ww,top,pw,_⟩ := (c.core p ep).2 {s}
  obtain ⟨j,ij,wj⟩ := bracket M r (br k) (show i ≠ w from fun eq ↦ disj i h (eq.symm ▸ ww))
  have hj := rule w ww ((top s (by simp)).resolve_left (ind _ _ ws ww)) j ij wj
  exact ⟨j,hj,fun m ↦ rc p j l hj (step M (br k) pw wj
    fun e ↦ no j p m ep (reverseRed M e)),ij⟩

theorem fiveOfFixed (small : AllSmall M L H W b) (low : AllSmall M H L W (7 - b))
    (upper : FixedClass M L H W b D) (lower : FixedClass M H L W (7 - b) E)
    (no : ∀ i p, D i → E p → ¬ Red (M.L i p)) : Colourable M 5 := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  have a := upper.witness k cov cut ind apart disj wy hz lx lower no
  have c := lower.witness (br k) swap rc ind disj apart wy lx hz
    (E := D) (by rwa [bd k]) (fun i p m n e ↦ no p i n m (reverseRed M e))
  have classes : Independent M (fun u ↦ D u ∨ E u) := by
    intro u v m n r
    rcases m with l|l <;> rcases n with t|t
    · exact upper.free u v l t r
    · exact no u v l t r
    · exact no v u t l (reverseRed M r)
    exact lower.free u v l t r
  have avoid (u v) (f : Lone M H W b u) (t : Lone M L W (7 - b) v)
      (r : Red (M.L u v)) : False :=
    t.1.2 ((upperIff (br k) swap rc ind disj apart wy lx f.1.1 t.1.1 r).mpr (f.2.1 _ r))
  have alone : Independent M (fun u ↦ Lone M H W b u ∨ Lone M L W (7 - b) u) := by
    intro u v m n r
    rcases m with l|l <;> rcases n with t|t
    · exact l.2.2 v t.1 r
    · exact avoid u v l t r
    · exact avoid v u t l (reverseRed M r)
    exact l.2.2 v t.1 r
  apply fiveClasses ind classes alone
    (sharedDirection k cov cut ind apart disj wy hz lx a c small low (.inl rfl))
    (sharedDirection k cov cut ind apart disj wy hz lx a c small low (.inr rfl))
  intro u
  rcases cov u with h|h|h
  · have := c.assign (br k) swap rc ind disj apart wy lx hz (by rwa [bd k]) h
    tauto
  · have := a.assign k cov cut ind apart disj wy hz lx low h
    tauto
  exact .inl h

/-- If all active upper complements are blank, they agree. The
opposite complements agree too, and the two classes can share a colour. -/
theorem sixNeedsSingle (six : ExactPalette M 6) : ActiveSingle M L H W b := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  by_contra no
  have fixed := fixedOfNoSingle k cov cut ind apart disj wy hz lx six no
  obtain ⟨small,low,sides⟩ := smallSides k cov cut ind apart disj wy hz lx six
  have good := (sides.resolve_left fun g ↦ no g.2.1).1.1
  obtain ⟨E,unique,_⟩ := fixedOfNoBlank (br k) swap rc ind disj apart wy lx hz six good
  obtain ⟨f,diff⟩ := fiveOfFixed k cov cut ind apart disj wy hz lx small low fixed unique
    (fun _ _ m n e ↦ blankCross k cov cut ind apart disj wy lx m (unique.core _ n) (reverseRed M e))
  obtain ⟨_,test⟩ := six.2
  obtain ⟨u,_,v,_,r,e⟩ := test f
  exact diff u v r e

end RACatalog.S0N2.RA79.IndependentCut
