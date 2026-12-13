/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FixedAnchor
public import Solution.Theory.RA79.FiniteCopies
public import Solution.Theory.RA79.TailIteration

/-!
# A first-order formulation of fixed ordinary anchoring

Inside one signed red neighbourhood two colours from an observer
occur beyond every point. This has only point quantifiers once the
three signs are fixed. It is equivalent to fixed anchoring with all
finite tests, and it allows an arbitrary infinite binary word.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal EndColumn
variable {X : Type*} {M : code.Rep X} {b a d : ℕ} {p z : X}

/-- Inside the points receiving label a from p, every point has a
later one receiving label d from z. -/
def RecursAbove (M : code.Rep X) (p z : X) (a b d : ℕ) :=
  ∀ t, M.L p t = a → ∃ x, M.L p x = a ∧ M.L t x = b ∧ M.L z x = d

theorem RecursAbove.probe (h : RecursAbove M p z a b d) (k : Blue b) (r : Red a) :
    ∃ q : Probe M, Far q b ∧ col q p = a ∧ col q z = d := by
  classical
  have one (F : Finset X) : ∃ x, M.L p x = a ∧ M.L z x = d ∧ Extreme M F b x := by
    obtain ⟨t,pt,high⟩ := IndependentCut.signedThreshold (M := M) k p r F
    obtain ⟨x,px,tx,zx⟩ := h t pt
    exact ⟨x,px,zx,high x px tx⟩
  choose f pf zf high using one
  let q : Probe M := ⟨f⟩
  obtain ⟨i,e,t⟩ := ((read q p).and (read q z)).exists
  exact ⟨q,fun F ↦ (large F).mono fun j sub x m ↦ high j x (sub m),
    e.symm.trans (pf i),t.symm.trans (zf i)⟩

theorem fixedAnchor_iff_recurs (k : Blue b) :
    FixedAnchor M b ↔ ∃ p z a d, Red a ∧ Red d ∧
      RecursAbove M p z a b d ∧ RecursAbove M p z a b b := by
  constructor
  · rintro ⟨p,z,a,d,r,s,h⟩
    refine ⟨p,z,a,d,r,s,fun t pt ↦ ?_,fun t pt ↦ ?_⟩
    · obtain ⟨x,_,high,m,_⟩ := h {t}
      exact ⟨x 0,(m 0).1,((high 0).1 _ (Finset.mem_singleton_self _)).resolve_left
        (comparable M r pt (m 0).1),(m 0).2.2.1⟩
    obtain ⟨_,y,high,m,_⟩ := h {t}
    exact ⟨y 0,(m 0).2.1,((high 0).2 _ (Finset.mem_singleton_self _)).resolve_left
      (comparable M r pt (m 0).2.1),(m 0).2.2.2.1⟩
  rintro ⟨p,z,a,d,r,s,h,g⟩
  obtain ⟨u,hu,pu,zu⟩ := h.probe k r
  obtain ⟨v,hv,pv,zv⟩ := g.probe k r
  refine UnsignedEnd.fixedOfDifference k hu hv p r pu pv (z := z)
    ((read u z).mono fun _ e ↦ (e.trans zu).symm ▸ s) ?_
  intro hit
  obtain ⟨_,t,e⟩ := (hit.and (read v z)).exists
  exact rb t k (e.trans zv)

/-- Fix both ordinary points and both red directions before choosing
the word or any tests. The whole word occurs in the original base. -/
theorem FixedAnchor.word (h : FixedAnchor M b) :
    ∃ p z a d, Red a ∧ Red d ∧ ∀ (word : ℕ → Bool) (F : Finset X), ∃ w : ℕ → X,
      (∀ i, M.L p (w i) = a ∧ M.L z (w i) = (if word i then d else b) ∧
        Extreme M F b (w i)) ∧ ∀ i j, i < j → M.L (w i) (w j) = b := by
  obtain ⟨p,z,a,d,r,s,h⟩ := h
  refine ⟨p,z,a,d,r,s,fun word F ↦ ?_⟩
  obtain ⟨x,y,high,m,chain⟩ := h F
  refine ⟨fun i ↦ if word i then x i else y i,fun i ↦ ?_,fun i j e ↦ ?_⟩
  · dsimp only
    split
    · exact ⟨(m i).1,(m i).2.2.1,(high i).1⟩
    exact ⟨(m i).2.1,(m i).2.2.2.1,(high i).2⟩
  obtain ⟨xx,xy,yx,yy⟩ := chain i j e
  dsimp only
  split <;> split <;> assumption

universe u v

/-- One extension for the entire order. Both labels are available at
each position, and both distinguishing points belong to the original
representation. The extension is chosen before the colouring. -/
theorem FixedAnchor.ordered {X : Type u} {M : code.Rep X} (h : FixedAnchor M b) :
    ∃ p z a d, Red a ∧ Red d ∧ ∀ (I : Type v) [LinearOrder I],
      ∃ (Y : Type (max u v)) (R : code.Rep Y) (e : X → Y) (s : I → Bool → Y),
        Function.Injective e ∧ (∀ x y, R.L (e x) (e y) = M.L x y) ∧ FiniteCopies M R ∧
        (∀ i c, R.L (e p) (s i c) = a ∧ R.L (e z) (s i c) = (if c then d else b)) ∧
        (∀ i j, i < j → ∀ c f, R.L (s i c) (s j f) = b) ∧
        (∀ i, R.L (s i true) (s i false) = b) ∧
        ∀ t i c, Red (R.L (e t) (s i c)) ∨ R.L (e t) (s i c) = b := by
  classical
  obtain ⟨p,z,a,d,r,u,h⟩ := h
  refine ⟨p,z,a,d,r,u,?_⟩
  intro I _
  choose x y high letters ord using h
  let J := Finset X × Finset I
  let U := Ultrafilter.of (atTop : Filter J)
  let R := Extension.rep M U
  let e : X → Germ (U : Filter J) X := Germ.const
  let rank (F : J) (i : I) := (F.2.filter (· < i)).card
  have large (F : J) : ∀ᶠ G in U, F ≤ G :=
    (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
  have lt {i j : I} (ij : i < j) : ∀ᶠ F in U, rank F i < rank F j := by
    apply (large (∅,{i})).mono
    intro F sub
    apply Finset.card_lt_card (s := F.2.filter (· < i)) (t := F.2.filter (· < j))
    constructor
    · intro t ht
      obtain ⟨m,n⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨m,n.trans ij⟩
    intro back
    exact (lt_irrefl i) (Finset.mem_filter.mp
      (back (Finset.mem_filter.mpr ⟨sub.2 (Finset.mem_singleton_self _),ij⟩))).2
  let s (i : I) (c : Bool) (F : J) := if c then x F.1 (rank F i) else y F.1 (rank F i)
  have old : ∀ t u, R.L (e t) (e u) = M.L t u := Extension.preserves M U
  have inj : Function.Injective e := fun t u eq ↦ (M.eq_zero_iff t u).mp
    ((old t u).symm.trans ((R.eq_zero_iff _ _).mpr eq))
  refine ⟨_,R,e,fun i c ↦ Germ.ofFun (s i c),inj,old,Extension.copies M U,?_,?_,?_,?_⟩
  · intro i c
    constructor
    · apply Extension.label_eq M U (x := fun _ ↦ p) (y := s i c)
      apply Eventually.of_forall
      intro F
      cases c
      · exact (letters F.1 (rank F i)).2.1
      exact (letters F.1 (rank F i)).1
    apply Extension.label_eq M U (x := fun _ ↦ z) (y := s i c)
    apply Eventually.of_forall
    intro F
    cases c
    · exact (letters F.1 (rank F i)).2.2.2.1
    exact (letters F.1 (rank F i)).2.2.1
  · intro i j ij c f
    apply Extension.label_eq M U
    apply (lt ij).mono
    intro F v
    obtain ⟨xx,xy,yx,yy⟩ := ord F.1 _ _ v
    cases c <;> cases f <;> first | exact xx | exact xy | exact yx | exact yy
  · intro i
    exact Extension.label_eq M U (x := s i true) (y := s i false)
      (Eventually.of_forall fun F ↦ (letters F.1 (rank F i)).2.2.2.2)
  intro t i c
  obtain ⟨F,sub,lab⟩ := ((large ({t},∅)).and (Extension.labels M U (fun _ ↦ t) (s i c))).exists
  change M.L t (s i c F) = R.L (e t) (Germ.ofFun (s i c)) at lab
  rw [← lab]
  have mt : t ∈ F.1 := sub.1 (Finset.mem_singleton_self _)
  cases c
  · exact (high _ (rank F i)).2 _ mt
  exact (high _ (rank F i)).1 _ mt

end RACatalog.S0N2.RA79
