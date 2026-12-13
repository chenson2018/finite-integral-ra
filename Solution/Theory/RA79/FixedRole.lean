/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SingleClass

/-! # Sharing the directions of a block across the separator -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)


variable {D E : X → Prop}

/-- Every sign missing at an upper vertex is represented off D. -/
structure Witnessed (M : code.Rep X) (L H W : X → Prop) (b : ℕ) (D : X → Prop) : Prop
    extends FixedClass M L H W b D where
  miss : ∀ i, H i → ∀ d, Red d → ¬ Returns M H W (7 - b) d i →
    ∃ v, H v ∧ ¬ D v ∧ M.L i v = d

def Lone (M : code.Rep X) (H W : X → Prop) (b : ℕ) (i : X) :=
  Outside M H W b i ∧ Both M H W (7 - b) i ∧
    ∀ v, Outside M H W b v → ¬ Red (M.L i v)

/-- A point off D missing the sign opposite to d, even when we
include centres from the other side with both returning signs. -/
def Direction (M : code.Rep X) (L H W D : X → Prop) (b d : ℕ) (i : X) :=
  H i ∧ ¬ D i ∧ ¬ Lone M H W b i ∧
    ∀ v, (H v ∧ ¬ D v) ∨ (L v ∧ Both M L W b v) → M.L i v ≠ 3 - d

theorem Direction.free (r : Red d) : Independent M (Direction M L H W D b d) := by
  intro i j h g e
  have := h.2.2.2 j (.inl ⟨g.1,g.2.1⟩)
  have := g.2.2.2 i (.inl ⟨h.1,h.2.1⟩)
  have := rev e rfl
  unfold Red at r e
  omega

theorem Direction.ret (a : Witnessed M L H W b D) (r : Red d)
    (g : Direction M L H W D b d i) : Returns M H W (7 - b) (3 - d) i := by
  by_contra n
  obtain ⟨v,m,o,e⟩ := a.miss i g.1 _ (rr r) n
  exact g.2.2.2 v (.inl ⟨m,o⟩) e

variable (a : Witnessed M L H W b D) (c : Witnessed M H L W (7 - b) E)
    (low : AllSmall M H L W (7 - b))

include k cov cut ind apart disj wy hz lx a

include low in
theorem Witnessed.assign (h : H i) :
    D i ∨ Lone M H W b i ∨ Direction M L H W D b 1 i ∨ Direction M L H W D b 2 i := by
  classical
  by_cases n : D i
  · exact .inl n
  by_cases lone : Lone M H W b i
  · exact .inr (.inl lone)
  have pick : ∃ d, Red d ∧ ∀ v, (H v ∧ ¬ D v) ∨ (L v ∧ Both M L W b v) → M.L i v ≠ d := by
    by_cases touch : ∃ j, H j ∧ ¬ D j ∧ Red (M.L i j)
    · obtain ⟨j,m,o,r⟩ := touch
      refine ⟨_,rr r,fun v g iv ↦ ?_⟩
      have put : ∃ A, Active M L H W b A ∧ A v := by
        rcases g with e|e
        · obtain ⟨A,f,_⟩ := activeCover k cov cut ind apart disj wy hz lx
            (I := fun _ ↦ False) (fun _ _ b ↦ b.elim) (fun _ b ↦ b.elim)
          exact ⟨A,f,a.mem f e.1 e.2⟩
        obtain ⟨A,f,t⟩ := activeCover k cov cut ind apart disj wy hz lx
          (I := fun u ↦ u = v) (by rintro _ _ rfl rfl; simp [Red,M.L_self])
          (by rintro _ rfl; exact e.2)
        exact ⟨A,f,t _ rfl⟩
      obtain ⟨A,f,t⟩ := put
      exact BlockPath f.block r ((rev (rr r) iv).trans (rd r)) rfl t (a.mem f h n) (a.mem f m o)
    have both : Both M H W (7 - b) i := by
      intro d r
      by_contra no
      have bad : ¬ Returns M H W (7 - b) d i := no
      obtain ⟨v,m,o,e⟩ := a.miss i h d r bad
      exact touch ⟨v,m,o,e.symm ▸ r⟩
    have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
    have rc (s t) (l : L s) (u : H t) (e : M.L s t = 7 - b) :=
      cut t s u l ((flip M (br k) e).trans (bd k))
    obtain ⟨B,f,t⟩ := activeCover (br k) swap rc ind disj apart wy lx hz
      (I := fun u ↦ u = i) (by rintro _ _ rfl rfl; simp [Red,M.L_self])
      (by rintro _ rfl; exact both)
    obtain ⟨d,r,miss⟩ := f.block _ (t _ rfl)
    refine ⟨d,r,fun v g e ↦ ?_⟩
    rcases g with o|o
    · exact touch ⟨v,o.1,o.2,e.symm ▸ r⟩
    exact miss v (by_contra fun m ↦ low B f v o.1 m (by rw [bd k]; exact o.2)) e
  obtain ⟨d,r,t⟩ := pick
  rcases r with rfl|rfl
  · exact .inr (.inr (.inr ⟨h,n,lone,t⟩))
  exact .inr (.inr (.inl ⟨h,n,lone,t⟩))


/-- In the missing direction a singleton outside the fixed class
can meet only centres returning in both signs across the cut. -/
theorem inactiveSingle (small : AllSmall M L H W b) (low : AllSmall M H L W (7 - b))
    (r : Red d) (t : Single M H W b d i) (n : ¬ D i) (l : L p) (ip : M.L i p = 3 - d) :
    Both M L W b p := by
  have e : Red (M.L i p) := ip.symm ▸ rr r
  classical
  have inside (A) (g : Active M L H W b A) := a.mem g t.1 n
  have never (q) (m : L q) (f : Both M L W b q) (iq : M.L i q = d) : False := by
    obtain ⟨_,A,g,o,_⟩ := forceSingle k cov cut ind apart disj wy hz lx small low r t m f iq
    exact o (inside A g.toActive)
  have both : Both M L W b p := by
    by_contra bad
    obtain ⟨G,all⟩ := eventuallyBoth k cov cut ind apart disj wy hz lx inside
    have s := reverseRed M e
    have ret := (upperIff k cov cut ind apart disj wy hz l t.1 s).mp t.2.1
    obtain ⟨q,m,_,⟨w,ww,top,wq,pw⟩,hit⟩ :=
      turnSignOver k cov cut ind apart disj wy hz l s ret bad {i} (insert i G)
    have iw := (top i (by simp)).resolve_left (comparable M s rfl pw)
    have tq := all w ww (fun _ g ↦ top _ (Finset.mem_insert_of_mem g)) iw q m.1 wq m.2.2
    have iq := (rev (rr s) (hit i (by simp) t.1 rfl)).trans (rd s)
    exact never q m.1 tq (by rw [iq,rev (rr r) ip,rd r])
  exact both

include c

theorem directionCross (small : AllSmall M L H W b) (low : AllSmall M H L W (7 - b))
    (r : Red d) (h : Direction M L H W D b d i)
    (g : Direction M H L W E (7 - b) d p) (ip : M.L i p = d) : False := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  have pi := rev r ip
  have ri := h.ret a r
  have rp := g.ret c r
  rw [bd k] at rp
  have si : Single M H W b (3 - d) i := by
    have rep := (upperIff k cov cut ind apart disj wy hz g.1 h.1
      (show Red (M.L p i) from pi.symm ▸ rr r)).mpr (by rw [pi]; exact rp)
    exact ⟨h.1,rep,ri,fun t ↦ g.2.2.2 i (.inr ⟨h.1,t⟩) pi⟩
  have tp := inactiveSingle k cov cut ind apart disj wy hz lx a small low (rr r) si h.2.1
    g.1 (ip.trans (rd r).symm)
  have np : ¬ Repeat M W (7 - b) p p := by
    intro f
    have t := (upperIff (br k) swap rc ind disj apart wy lx h.1 g.1
      (show Red (M.L i p) from ip.symm ▸ r)).mp f
    rw [ip] at t
    exact g.2.2.2 i (.inr ⟨h.1,twoReturns r t (rr r) ri (by unfold Red at r; omega)⟩) pi
  obtain ⟨q,m,e⟩ : ∃ q, Outside M L W (7 - b) q ∧ Red (M.L p q) :=
    by_contra fun no ↦ g.2.2.1 ⟨⟨g.1,np⟩,by rwa [bd k],fun q m e ↦ no ⟨q,m,e⟩⟩
  have ne := g.2.2.2 q (.inl ⟨m.1,fun eq ↦ m.2 (c.core q eq).2⟩)
  have pq : M.L p q = d := by unfold Red at r e; omega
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

theorem sharedDirection (small : AllSmall M L H W b) (low : AllSmall M H L W (7 - b))
    (r : Red d) :
    Independent M (fun u ↦ Direction M L H W D b d u ∨ Direction M H L W E (7 - b) d u) := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  have cross (i p) (h : Direction M L H W D b d i) (g : Direction M H L W E (7 - b) d p)
      (e : Red (M.L i p)) : False := by
    by_cases ip : M.L i p = d
    · exact directionCross k cov cut ind apart disj wy hz lx a c small low r h g ip
    have pi : M.L p i = d := by have := rev e rfl; unfold Red at e r; omega
    exact directionCross (br k) swap rc ind disj apart wy lx hz c
      (by rw [bd k]; exact a) low (by rwa [bd k]) r g
      (by rw [bd k]; exact h) pi
  intro i j h g e
  rcases h with h|h <;> rcases g with g|g
  · exact Direction.free r i j h g e
  · exact cross i j h g e
  · exact cross j i g h (reverseRed M e)
  exact Direction.free r i j h g e

end RACatalog.S0N2.RA79.IndependentCut
