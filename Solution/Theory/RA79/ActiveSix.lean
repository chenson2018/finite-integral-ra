/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ActiveBlock

/-! # Six colours require a missing sign on both sides -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)


theorem Single.ofCover {A : X → Prop} (a : UniformCover M L H W b A)
    (s : Single M H W b d i) (n : ¬ A i) (r : Red d)
    (h : H j) (m : ¬ A j) : Single M H W b d j := by
  have eq := a.signs i j s.1 n h m
  have ret : d ∈ LowSigns M H W b j := by rw [← eq]; exact ⟨r,s.2.2.1⟩
  refine ⟨h,a.core j h m,ret.2,fun all ↦ s.2.2.2 fun e t ↦ ?_⟩
  have g : e ∈ LowSigns M H W b i := by rw [eq]; exact ⟨t,all e t⟩
  exact g.2

include k cov cut ind apart disj wy hz lx

omit hz in
/-- One recurrent and one nonrecurrent point complete simultaneous
red triangles with any finite sample of a singleton complement. -/
theorem ActiveSingle.samples (single : ActiveSingle M L H W b) :
    ∃ A d, Active M L H W b A ∧ Red d ∧ (∃ i, H i ∧ ¬ A i) ∧
      (∀ i, H i → ¬ A i → Single M H W b d i) ∧
      ∀ F G : Finset X, ∃ p q, Between M L W b G p ∧ Between M L W b G q ∧
        Core M L W (7-b) p ∧ Outside M L W (7-b) q ∧ M.L p q = d ∧
        (¬ Both M L W b p ∨ ¬ Both M L W b q) ∧
        ∀ j ∈ F, H j → ¬ A j → M.L j p = d ∧ M.L q j = d := by
  obtain ⟨A,a,i,n,d,r,t⟩ := single
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s v) (l : L s) (h : H v) (e : M.L s v = 7 - b) :=
    cut v s h l ((flip M (br k) e).trans (bd k))
  refine ⟨A,d,a,r,⟨i,t.1,n⟩,fun _ h m ↦ t.ofCover a.toUniformCover n r h m,fun F G ↦ ?_⟩
  have test (u) (l : L u) (e : Red (M.L i u)) :
      Repeat M W (7-b) u u ↔ M.L i u = d := by
    rw [upperIff (br k) swap rc ind disj apart wy lx t.1 l e]
    exact ⟨t.eq r e,fun eq ↦ by rw [eq]; exact t.2.2.1⟩
  obtain ⟨p,q,s,g,u,v,bad,pi,iq,qp,hit⟩ := a.pairs i t.1 n F G
  have ip := rev g pi
  have left := test p u.1 (ip.symm ▸ rr g)
  have right := test q v.1 (iq.symm ▸ g)
  by_cases eq : s = d
  · rw [eq] at iq qp hit ip
    exact ⟨q,p,v,u,⟨v.1,right.mpr iq⟩,
      ⟨u.1,fun rep ↦ by have := left.mp rep; unfold Red at r; omega⟩,qp,
      .inr bad,fun j f h m ↦ (hit j f h m).symm⟩
  have other : 3 - s = d := by unfold Red at g r; omega
  refine ⟨p,q,u,v,⟨u.1,left.mpr (ip.trans other)⟩,
    ⟨v.1,fun rep ↦ eq (iq.symm.trans (right.mp rep))⟩,(rev g qp).trans other,.inl bad,
    fun j f h m ↦ ?_⟩
  have z := hit j f h m
  exact ⟨(rev g z.1).trans other,(rev g z.2).trans other⟩

/-- Only one side is assumed to have full complements. On the other
side we distinguish whether every forced block leaves a full complement. -/
theorem fiveOfFull (upper : AllFull M L H W b) : Colourable M 5 := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  by_contra no
  have lower (A) (a : Active M L H W b A) :
      ∃ B, Active M H L W (7 - b) B ∧ (∀ i, H i → ¬ A i → B i) ∧
        ∀ q, L q → ¬ B q → Both M L W b q := by
    obtain ⟨B,c,inc⟩ := activeCover (br k) swap rc ind disj apart wy lx hz a.free
      (fun i m ↦ upper A a i m.1 m.2)
    refine ⟨B,c,fun i h n ↦ inc i ⟨h,n⟩,fun q l out ↦ ?_⟩
    by_contra bad
    have paired : Paired M L H W b A B := by
      refine ⟨upper,a,c,fun i h n ↦ inc i ⟨h,n⟩,fun p g t ↦ ?_⟩
      by_contra m
      apply bad
      intro d r
      have e : d ∈ LowSigns M L W (7-b) q := by
        rw [c.signs q p l out g m]
        exact ⟨r,by rw [bd k]; exact t d r⟩
      have ret := e.2
      rw [bd k] at ret
      exact ret
    exact no (paired.five k cov cut ind apart disj wy hz lx)
  have free := independentOfPairing k cov cut ind apart disj wy hz lx lower
  obtain ⟨A,a,put⟩ := activeCover k cov cut ind apart disj wy hz lx free (fun _ m ↦ m)
  obtain ⟨B,c,inc,all⟩ := lower A a
  have rest (v) (n : ¬ A v) (m : ¬ B v) : W v := by
    rcases cov v with u|u|u
    · exact (n (put v (all v u m))).elim
    · exact (m (inc v u n)).elim
    exact u
  obtain ⟨f,diff⟩ := palette M a.block c.block (fun _ ↦ (0 : Fin 1))
  refine no ⟨f,fun u v r e ↦ ?_⟩
  obtain ⟨g,t,h,s,_⟩ := diff u v r e
  exact ind u v (rest u g t) (rest v h s) r

theorem sixNotFull (six : ExactPalette M 6) : ¬ AllFull M L H W b := by
  intro full
  obtain ⟨f,diff⟩ := fiveOfFull k cov cut ind apart disj wy hz lx full
  obtain ⟨_,test⟩ := six.2
  obtain ⟨u,_,v,_,r,e⟩ := test f
  exact diff u v r e

/-- Choose the orientation with no blank recurrent point. We can
require the independent complement on that side to have a singleton
type, and the complement on the opposite side to miss a sign. -/
def SingletonSide (M : code.Rep X) (L H W : X → Prop) (b : ℕ) :=
  RecurringContacts M L H W b ∧ ActiveSingle M L H W b ∧ ¬ AllFull M H L W (7-b)

theorem sixSingle (six : ExactPalette M 6) :
    SingletonSide M L H W b ∨ SingletonSide M H L W (7-b) := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  have upper := sixNotFull k cov cut ind apart disj wy hz lx six
  have lower := sixNotFull (br k) swap rc ind disj apart wy lx hz six
  rcases sixContacts k cov cut ind apart disj wy hz lx six with a|a
  · exact .inl ⟨a,by_contra fun n ↦ upper (fullUnlessSingle n a.1),lower⟩
  exact .inr ⟨a,by_contra fun n ↦ lower (fullUnlessSingle n a.1),by rwa [bd k]⟩

end RACatalog.S0N2.RA79.IndependentCut
