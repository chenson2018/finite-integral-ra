/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointBlock
public import Solution.Theory.RA79.CutCover

/-! # Independent complements with a common set of returning signs -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

/-- A block whose upper complement has a common low type. -/
structure UniformCover (M : code.Rep X) (L H W : X → Prop) (b : ℕ) (A : X → Prop) : Prop where
  block : Block M A
  free : Independent M (fun i ↦ H i ∧ ¬ A i)
  core : ∀ i, H i → ¬ A i → Repeat M W b i i
  signs : ∀ i j, H i → ¬ A i → H j → ¬ A j → LowSigns M H W b i = LowSigns M H W b j
  sample : ∀ i, H i → ¬ A i → ∀ d, Red d → ∀ F : Finset X,
    OftenBetween M L W b fun p ↦ M.L i p = d ∧ ∀ j ∈ F, H j → ¬ A j → M.L j p = d

/-- Keep track of the points with a missing sign used to build the cover. -/
structure Active (M : code.Rep X) (L H W : X → Prop) (b : ℕ) (A : X → Prop) : Prop
    extends UniformCover M L H W b A where
  exit : ∀ i, ¬ A i → ∃ w, W w ∧ M.L i w = b
  pairs : ∀ i, H i → ¬ A i → ∀ F G : Finset X, ∃ p q d, Red d ∧
    Between M L W b G p ∧ Between M L W b G q ∧ ¬ Both M L W b p ∧
    M.L p i = d ∧ M.L i q = d ∧ M.L q p = d ∧
    ∀ j ∈ F, H j → ¬ A j → M.L p j = d ∧ M.L j q = d

theorem Active.late {A : X → Prop} (a : Active M L H W b A) (h : H i) (n : ¬ A i) :
    OftenBetween M L W b fun p ↦ ¬ Both M L W b p ∧ Red (M.L p i) := by
  intro G
  obtain ⟨p,_,_,r,m,_,bad,e,_⟩ := a.pairs i h n ∅ G
  exact ⟨p,m,bad,e.symm ▸ r⟩

/-- An empty low type at a recurrent upper point. -/
def Blank (M : code.Rep X) (H W : X → Prop) (b : ℕ) (i : X) :=
  Core M H W b i ∧ ∀ d, Red d → ¬ Returns M H W (7 - b) d i

include k cov cut ind apart disj wy hz lx

omit apart lx in
theorem UniformCover.nonempty {A : X → Prop} (g : UniformCover M L H W b A) :
    ∃ i, H i ∧ ¬ A i := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  obtain ⟨o,_,ho,_,hit⟩ := manyExits M (br k) swap rc ind hz wy
    (fun e ↦ disj z hz (e ▸ wy)) ∅
  by_contra! h
  obtain ⟨d,r,n⟩ := g.block o (h o ho)
  obtain ⟨j,c,e⟩ := hit d r
  exact n j (h j c) e

theorem activeRaw {I J P : X → Prop} (chooseBelow : Samples M L W b I J P) :
    ∃ A, Active M L H W b A ∧ (∀ i, I i → A i) ∧ (∀ i, J i → ¬ A i) ∧
      ∀ i, H i → ¬ A i → OftenBetween M L W b fun p ↦
        ¬ Both M L W b p ∧ P p ∧ Red (M.L p i) := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  obtain ⟨A,blk,contains,excludes,free,test⟩ := coverRaw k cov cut ind chooseBelow
  have core (i) (_ : H i) (n : ¬ A i) : Repeat M W b i i := by
    intro G
    obtain ⟨w,_,_,m,e,_,_,_,_,_,_,rule⟩ := test (insert i G)
    have iw := ((rule i (by simp)).2 n).1
    exact ⟨w,m,fun _ h ↦ e _ (Finset.mem_insert_of_mem h),iw,iw⟩
  have sample (i) (a : H i) (n : ¬ A i) (d) (r : Red d) (F : Finset X) :
      OftenBetween M L W b fun p ↦ M.L i p = d ∧ ∀ j ∈ F, H j → ¬ A j → M.L j p = d := by
    intro G
    obtain ⟨w,p,e,ww,ex,l,wp,s,bad,_,exit,rule⟩ := test (insert i (F ∪ G))
    have pi := ((rule i (by simp)).2 n).2 a
    have hit (j) (f : j ∈ F) (u : H j) (m : ¬ A j) :=
      ((rule j (by simp [f])).2 m).2 u
    by_cases o : d = 3 - e
    · subst d
      exact ⟨p,⟨l,⟨w,ww,fun j f ↦ ex j (by simp [f]),wp⟩,exit⟩,rev s pi,
        fun j f u m ↦ rev s (hit j f u m)⟩
    have ret := (upperIff k cov cut ind apart disj wy hz l a
      (show Red (M.L p i) from pi.symm ▸ s)).mp (core i a n)
    rw [pi] at ret
    obtain ⟨q,g,_,f⟩ := turnSign k cov cut ind apart disj wy hz l s ret bad (insert i F) G
    have eq : 3 - (3 - e) = d := by unfold Red at *; omega
    exact ⟨q,g,(rev (rr s) (f i (by simp) a pi)).trans eq,fun j e u m ↦
      (rev (rr s) (f j (Finset.mem_insert_of_mem e) u (hit j e u m))).trans eq⟩
  have late (i) (a : H i) (n : ¬ A i) : OftenBetween M L W b fun p ↦
      ¬ Both M L W b p ∧ P p ∧ Red (M.L p i) := by
    intro G
    obtain ⟨w,p,e,ww,ex,l,wp,s,bad,good,exit,rule⟩ := test (insert i G)
    have pi := ((rule i (by simp)).2 n).2 a
    exact ⟨p,⟨l,⟨w,ww,fun _ m ↦ ex _ (Finset.mem_insert_of_mem m),wp⟩,exit⟩,bad,good,pi.symm ▸ s⟩
  refine ⟨A,⟨⟨blk,free,core,?_,sample⟩,?_,?_⟩,contains,excludes,late⟩
  case refine_2 =>
    intro i n
    obtain ⟨w,_,_,ww,_,_,_,_,_,_,_,rule⟩ := test {i}
    exact ⟨w,ww,((rule i (by simp)).2 n).1⟩
  case refine_3 =>
    intro i a n F G
    obtain ⟨w,p,d,ww,ex,l,wp,r,bad,_,exit,rule⟩ := test (insert i (F ∪ G))
    have pi := ((rule i (by simp)).2 n).2 a
    have ret := (upperIff k cov cut ind apart disj wy hz l a
      (show Red (M.L p i) from pi.symm ▸ r)).mp (core i a n)
    rw [pi] at ret
    obtain ⟨q,g,pq,f⟩ := turnSign k cov cut ind apart disj wy hz l r ret bad (insert i F) G
    refine ⟨p,q,d,r,⟨l,⟨w,ww,fun j m ↦ ex j (by simp [m]),wp⟩,exit⟩,g,bad,pi,
      (rev (rr r) (f i (by simp) a pi)).trans (rd r),
      (rev (rr r) pq).trans (rd r),fun j m u e ↦ ?_⟩
    have pj := ((rule j (by simp [m])).2 e).2 u
    exact ⟨pj,(rev (rr r) (f j (Finset.mem_insert_of_mem m) u pj)).trans (rd r)⟩
  intro i j a n c m
  ext d
  simp only [LowSigns,Set.mem_ofPred_eq]
  apply and_congr_right
  intro r
  obtain ⟨p,g,ip,f⟩ := sample i a n d r {j} ∅
  have jp := f j (by simp) c m
  have l := g.1
  have f := upperIff (br k) swap rc ind disj apart wy lx a l
    (show Red (M.L i p) from ip.symm ▸ r)
  have g := upperIff (br k) swap rc ind disj apart wy lx c l
    (show Red (M.L j p) from jp.symm ▸ r)
  rw [ip] at f
  rw [jp] at g
  exact f.symm.trans g

theorem activeOf {I P : X → Prop}
    (chooseBelow : ∀ F : Finset X, OftenBetween M L W b fun p ↦
      ¬ Both M L W b p ∧ P p ∧ ∀ i ∈ F, I i → M.L p i = b) :
    ∃ A, Active M L H W b A ∧ (∀ i, I i → A i) ∧
      ∀ i, H i → ¬ A i → OftenBetween M L W b fun p ↦
        ¬ Both M L W b p ∧ P p ∧ Red (M.L p i) := by
  obtain ⟨A,a,c,_,t⟩ := activeRaw k cov cut ind apart disj wy hz lx (samplesOfBelow k chooseBelow)
  exact ⟨A,a,c,t⟩

theorem activeCover {I : X → Prop} (chain : Independent M I)
    (all : ∀ i, I i → Both M L W b i) :
    ∃ A, Active M L H W b A ∧ ∀ i, I i → A i := by
  obtain ⟨A,g,m,_⟩ := activeOf k cov cut ind apart disj wy hz lx
    (I := I) (P := fun _ ↦ True) (fun E G ↦ by
      obtain ⟨q,o,s,t⟩ := missingBelow k cov cut ind apart disj lx wy hz chain all E G
      exact ⟨q,o,s,trivial,t⟩)
  exact ⟨A,g,m⟩

theorem uniformCover {I : X → Prop} (chain : Independent M I)
    (all : ∀ i, I i → Both M L W b i) :
    ∃ A, UniformCover M L H W b A ∧ ∀ i, I i → A i := by
  obtain ⟨A,g,m⟩ := activeCover k cov cut ind apart disj wy hz lx chain all
  exact ⟨A,g.toUniformCover,m⟩

omit hz in
theorem blankCross (a : Blank M H W b i) (c : Core M L W (7 - b) p) :
    ¬ Red (M.L p i) := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  intro e
  exact a.2 _ (reverseRed M e)
    ((upperIff (br k) swap rc ind disj apart wy lx a.1.1 c.1 (reverseRed M e)).mp c.2)

theorem blankOfNoCross
    (cross : ∀ i p, Core M H W b i → Core M L W (7 - b) p → ¬ Red (M.L p i)) :
    ∃ i, Blank M H W b i := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  obtain ⟨A,g,_⟩ := uniformCover k cov cut ind apart disj wy hz lx
    (I := fun _ ↦ False) (fun _ _ n ↦ n.elim) (fun _ n ↦ n.elim)
  obtain ⟨i,h,n⟩ := g.nonempty k cov cut ind disj wy hz
  have a : Core M H W b i := ⟨h,g.core i h n⟩
  refine ⟨i,a,fun d r ret ↦ ?_⟩
  obtain ⟨p,⟨l,_⟩,e,_⟩ := g.sample i h n d r ∅ ∅
  have red : Red (M.L i p) := e.symm ▸ r
  have t := upperIff (br k) swap rc ind disj apart wy lx h l red
  rw [e] at t
  exact cross i p a ⟨l,t.mpr ret⟩ (reverseRed M red)

end RACatalog.S0N2.RA79.IndependentCut
