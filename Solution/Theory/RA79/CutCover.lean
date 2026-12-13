/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LowerSample

/-!
# A block and an independent set on each side

At a point with a missing tail, all recurrent upper neighbours
have the same red sign. On a suitable limit of high members of the
separator this gives an independent set of blue predecessors in H.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {L H W : X → Prop} {x y z : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)

include k cov cut ind

theorem oneSign {p v : X} (l : L p) (wv : W v) (pv : M.L p v = b)
    (no : ¬ Both M L W b p) :
    ∃ d, Red d ∧ ∀ i, H i → Repeat M W b i i → Red (M.L p i) → M.L p i = d := by
  classical
  unfold Both at no
  push Not at no
  obtain ⟨d,r,miss⟩ := no
  refine ⟨_,rr r,fun i a rep pi ↦ ?_⟩
  by_cases eq : M.L p i = d
  · obtain ⟨w,ww,hi,iw,_⟩ := rep {v}
    have vw := (hi _ (by simp)).resolve_left (ind _ _ wv ww)
    obtain ⟨t,wt,pt,tail⟩ := fibreTail k cov cut ind a l pi wv pv ww vw iw
    obtain ⟨h,ph,th,bad⟩ := miss t wt (pt.trans eq)
    obtain ⟨wh,_,mid⟩ := tail h (ph.trans eq.symm) th
    obtain ⟨q,hq,qp,n⟩ := bad wh
    exact (n (mid _ hq qp).1).elim
  unfold Red at *
  omega

variable (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (lx : L x) (wy : W y) (hz : H z)
include apart disj lx wy hz

variable {I : X → Prop} (chain : Independent M I) (all : ∀ i, I i → Both M L W b i)

/-- Keep the actual separator vertex in the finite sample. -/
def Samples (M : code.Rep X) (L W : X → Prop) (b : ℕ) (I J P : X → Prop) :=
  ∀ F G : Finset X, ∃ h p, W h ∧ Extreme M G b h ∧ L p ∧ M.L h p = b ∧
    (∃ v, W v ∧ M.L p v = b) ∧ ¬ Both M L W b p ∧ P p ∧
    (∀ i ∈ F, I i → Red (M.L i h)) ∧ ∀ i ∈ F, J i → ¬ Red (M.L i h)

omit cov cut ind apart disj lx wy hz in
theorem samplesOfBelow {P : X → Prop}
    (chooseBelow : ∀ F : Finset X, OftenBetween M L W b fun p ↦
      ¬ Both M L W b p ∧ P p ∧ ∀ i ∈ F, I i → M.L p i = b) :
    Samples M L W b I (fun _ ↦ False) P := by
  classical
  intro F G
  obtain ⟨p,⟨l,⟨h,w,top,hp⟩,exit⟩,no,good,earlier⟩ := chooseBelow F (F ∪ G)
  refine ⟨h,p,w,fun i m ↦ top i (Finset.mem_union_right _ m),l,hp,exit,no,good,
    fun i m a ↦ ?_,fun _ _ n ↦ n.elim⟩
  exact (top i (Finset.mem_union_left _ m)).resolve_right fun e ↦ tri k e hp (earlier i m a)

omit apart disj lx wy hz in
theorem belowRaw {J P : X → Prop}
    (chooseBelow : Samples M L W b I J P) (F : Finset X) :
    ∃ h p d, W h ∧ Extreme M F b h ∧ L p ∧ M.L h p = b ∧ Red d ∧ ¬ Both M L W b p ∧ P p ∧
      (∃ v, W v ∧ M.L p v = b) ∧ (∀ i ∈ F, I i → Red (M.L i h)) ∧
      (∀ i ∈ F, J i → ¬ Red (M.L i h)) ∧ ∀ i ∈ F, H i → M.L i h = b → M.L p i = d := by
  classical
  have test (i : X) : ∃ E : Finset X, ∀ h, W h → Extreme M E b h →
      M.L i h = b → Repeat M W b i i := by
    by_cases r : Repeat M W b i i
    · exact ⟨∅,fun _ _ _ _ ↦ r⟩
    unfold Repeat at r
    push Not at r
    obtain ⟨E,m⟩ := r
    exact ⟨E,fun h w t a ↦ (m h w t a a).elim⟩
  choose E rule using test
  obtain ⟨h,p,w,top,l,hp,⟨v,u,pv⟩,no,good,hit,avoid⟩ :=
    chooseBelow F (F ∪ F.biUnion E)
  obtain ⟨d,r,m⟩ := oneSign k cov cut ind l u pv no
  refine ⟨h,p,d,w,fun i f ↦ top i (Finset.mem_union_left _ f),l,hp,r,no,good,⟨v,u,pv⟩,
    hit,avoid,fun i f a ih ↦ ?_⟩
  have rep := rule i h w (fun j t ↦ top j (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i,f,t⟩))) ih
  exact m i a rep (reverseRed M (by_contra fun n ↦ cut i p a l (step M k ih hp n)))

omit apart disj lx wy hz in
theorem coverRaw {J P : X → Prop}
    (chooseBelow : Samples M L W b I J P) :
    ∃ A : X → Prop, Block M A ∧ (∀ i, I i → A i) ∧ (∀ i, J i → ¬ A i) ∧
      Independent M (fun i ↦ H i ∧ ¬ A i) ∧
      ∀ F : Finset X, ∃ h p d, W h ∧ Extreme M F b h ∧ L p ∧ M.L h p = b ∧ Red d ∧
        ¬ Both M L W b p ∧ P p ∧ (∃ v, W v ∧ M.L p v = b) ∧
        ∀ i ∈ F, (A i → Red (M.L i h)) ∧
          (¬ A i → M.L i h = b ∧ (H i → M.L p i = d)) := by
  classical
  choose h p d wh top lp hp r no good ex hitI missJ rule using
    belowRaw k cov cut ind chooseBelow
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  let A (i) := ∀ᶠ F in f, Red (M.L i (h F))
  have matchA (i) : ∀ᶠ F in f, A i ↔ Red (M.L i (h F)) := by
    by_cases a : A i
    · exact (show ∀ᶠ F in f, Red (M.L i (h F)) from a).mono fun _ b ↦ iff_of_true a b
    have nr : ∀ᶠ F in f, ¬ Red (M.L i (h F)) :=
      Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp a)
    exact nr.mono fun _ b ↦ iff_of_false a b
  have get (F : Finset X) : ∃ G : Finset X, F ⊆ G ∧ ∀ i ∈ F, A i ↔ Red (M.L i (h G)) := by
    have big : ∀ᶠ G in f, F ⊆ G := (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
    exact (big.and ((eventually_all_finset F).mpr fun i _ ↦ matchA i)).exists
  refine ⟨A,limitBlock M (f := f) h (fun _ a ↦ a),?_,?_,?_,fun F ↦ ?_⟩
  · intro i a
    apply (show ∀ᶠ F in f, {i} ⊆ F from
      (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)).mono
    exact fun F m ↦ hitI F i (m (Finset.mem_singleton_self i)) a
  · intro i m n
    obtain ⟨G,sub,e⟩ := get {i}
    exact missJ G i (sub (by simp)) m ((e i (by simp)).mp n)
  · rintro i j ⟨a,u⟩ ⟨c,v⟩
    obtain ⟨G,sub,e⟩ := get {i,j}
    have hit (t) (m : t ∈ ({i,j} : Finset X)) (n : ¬ A t) (g : H t) :=
      rule G t (sub m) g ((top G t (sub m)).resolve_left (mt (e t m).mpr n))
    exact comparable M (r G) (hit i (by simp) u a) (hit j (by simp) v c)
  obtain ⟨G,sub,e⟩ := get F
  refine ⟨_,_,_,wh G,fun i m ↦ top G i (sub m),lp G,hp G,r G,no G,good G,ex G,fun i m ↦
    ⟨(e i m).mp,fun n ↦ ?_⟩⟩
  have ih := (top G i (sub m)).resolve_left (mt (e i m).mpr n)
  exact ⟨ih,fun a ↦ rule G i (sub m) a ih⟩

omit apart disj lx wy hz in
theorem belowSampleOf {P : X → Prop}
    (chooseBelow : ∀ F : Finset X, OftenBetween M L W b fun p ↦
      ¬ Both M L W b p ∧ P p ∧ ∀ i ∈ F, I i → M.L p i = b) (F : Finset X) :
    ∃ h p d, W h ∧ Extreme M F b h ∧ L p ∧ M.L h p = b ∧ Red d ∧ ¬ Both M L W b p ∧ P p ∧
      (∃ v, W v ∧ M.L p v = b) ∧ (∀ i ∈ F, I i → Red (M.L i h)) ∧
      ∀ i ∈ F, H i → M.L i h = b → M.L p i = d := by
  obtain ⟨h,p,d,w,m,l,e,r,n,g,v,t,_,f⟩ :=
    belowRaw k cov cut ind (samplesOfBelow k chooseBelow) F
  exact ⟨h,p,d,w,m,l,e,r,n,g,v,t,f⟩

omit apart disj lx wy hz in
theorem coverSampleOf {P : X → Prop}
    (chooseBelow : ∀ F : Finset X, OftenBetween M L W b fun p ↦
      ¬ Both M L W b p ∧ P p ∧ ∀ i ∈ F, I i → M.L p i = b) :
    ∃ A : X → Prop, Block M A ∧ (∀ i, I i → A i) ∧ Independent M (fun i ↦ H i ∧ ¬ A i) ∧
      ∀ F : Finset X, ∃ h p d, W h ∧ Extreme M F b h ∧ L p ∧ M.L h p = b ∧ Red d ∧
        ¬ Both M L W b p ∧ P p ∧ (∃ v, W v ∧ M.L p v = b) ∧
        ∀ i ∈ F, (A i → Red (M.L i h)) ∧
          (¬ A i → M.L i h = b ∧ (H i → M.L p i = d)) := by
  obtain ⟨A,a,c,_,g,t⟩ := coverRaw k cov cut ind (samplesOfBelow k chooseBelow)
  exact ⟨A,a,c,g,t⟩

include chain all in
theorem belowSample (F : Finset X) :
    ∃ h p d, W h ∧ Extreme M F b h ∧ L p ∧ M.L h p = b ∧ Red d ∧ ¬ Both M L W b p ∧
      (∃ v, W v ∧ M.L p v = b) ∧ (∀ i ∈ F, I i → Red (M.L i h)) ∧
      ∀ i ∈ F, H i → M.L i h = b → M.L p i = d := by
  obtain ⟨h,p,d,m,e,l,g,r,n,_,v,w⟩ := belowSampleOf k cov cut ind
    (I := I) (P := fun _ ↦ True) (fun E G ↦ by
      obtain ⟨q,o,s,t⟩ := missingBelow k cov cut ind apart disj lx wy hz chain all E G
      exact ⟨q,o,s,trivial,t⟩) F
  exact ⟨h,p,d,m,e,l,g,r,n,v,w⟩

include chain all in
theorem coverSample :
    ∃ A : X → Prop, Block M A ∧ (∀ i, I i → A i) ∧ Independent M (fun i ↦ H i ∧ ¬ A i) ∧
      ∀ F : Finset X, ∃ h p d, W h ∧ Extreme M F b h ∧ L p ∧ M.L h p = b ∧ Red d ∧
        ¬ Both M L W b p ∧ (∃ v, W v ∧ M.L p v = b) ∧
        ∀ i ∈ F, (A i → Red (M.L i h)) ∧
          (¬ A i → M.L i h = b ∧ (H i → M.L p i = d)) := by
  obtain ⟨A,m,c,f,t⟩ := coverSampleOf k cov cut ind
    (I := I) (P := fun _ ↦ True) (fun E G ↦ by
      obtain ⟨q,o,s,t⟩ := missingBelow k cov cut ind apart disj lx wy hz chain all E G
      exact ⟨q,o,s,trivial,t⟩)
  refine ⟨A,m,c,f,fun F ↦ ?_⟩
  obtain ⟨h,p,d,w,e,l,g,r,n,_,v,j⟩ := t F
  exact ⟨h,p,d,w,e,l,g,r,n,v,j⟩

theorem independentBelow (F : Finset X) :
    ∃ h p d, W h ∧ Extreme M F b h ∧ L p ∧ M.L h p = b ∧ Red d ∧
      ∀ i ∈ F, H i → M.L i h = b → M.L p i = d := by
  obtain ⟨h,p,d,w,t,l,e,r,_,_,_,rule⟩ := belowSample k cov cut ind apart disj lx wy hz
    (I := fun _ ↦ False) (fun _ _ a ↦ a.elim) (fun _ a ↦ a.elim) F
  exact ⟨h,p,d,w,t,l,e,r,rule⟩

theorem independentCover :
    ∃ A : X → Prop, Block M A ∧ Independent M (fun i ↦ H i ∧ ¬ A i) ∧
      ∀ F : Finset X, ∃ h p d, W h ∧ Extreme M F b h ∧ L p ∧ M.L h p = b ∧ Red d ∧
        ∀ i ∈ F, (A i → Red (M.L i h)) ∧
          (¬ A i → M.L i h = b ∧ (H i → M.L p i = d)) := by
  obtain ⟨A,m,_,c,test⟩ := coverSample k cov cut ind apart disj lx wy hz
    (I := fun _ ↦ False) (fun _ _ a ↦ a.elim) (fun _ a ↦ a.elim)
  refine ⟨A,m,c,fun F ↦ ?_⟩
  obtain ⟨h,p,d,w,t,l,e,r,_,_,rule⟩ := test F
  exact ⟨h,p,d,w,t,l,e,r,rule⟩

end RACatalog.S0N2.RA79.IndependentCut
