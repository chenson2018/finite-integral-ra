/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FifteenPartners

/-!
# Uniform ordinary rectangles on the part that sends mixed hits

A finite list covering the probes by rectangles gives simultaneous
sets on the other end. The ordinary region to be covered can be
restricted by any fixed predicate.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X I : Type*} {M : code.Rep X} {b : ℕ}

theorem uniformRectangles (P : X → Prop) (T : I → Ultrafilter X)
    (cover : ∀ H, AtEnd M b H → (∀ᶠ x in H, P x) → ∃ i, Rectangle M H (T i)) :
    ∃ (F : Finset X) (S : I → Set X), (∀ i, S i ∈ T i) ∧
      ∀ x, Extreme M F b x → P x → ∃ i, ∀ y ∈ S i, Red (M.L x y) := by
  classical
  by_contra! bad
  let J := Finset X × Finset (Set X)
  let S (j : J) (i : I) : Set X := {y | ∀ A ∈ j.2, A ∈ T i → y ∈ A}
  have mem (j : J) (i : I) : S j i ∈ T i := by
    apply (eventually_all_finset j.2).mpr
    intro A _
    by_cases e : A ∈ T i
    · exact (show ∀ᶠ z in T i, z ∈ A from e).mono fun _ t _ ↦ t
    exact Eventually.of_forall fun _ t ↦ (e t).elim
  choose x far good miss using fun j : J ↦ bad j.1 (S j) (mem j)
  let V := Ultrafilter.of (atTop : Filter J)
  have big (j : J) : ∀ᶠ l in V, j ≤ l :=
    (eventually_ge_atTop j).filter_mono (Ultrafilter.of_le _)
  have hi : AtEnd M b (V.map x) :=
    fun F ↦ (big (F,∅)).mono fun j m p a ↦ far j p (m.1 a)
  obtain ⟨i,r⟩ := cover (V.map x) hi (show ∀ᶠ j in V, P (x j) from
    Eventually.of_forall good)
  obtain ⟨A,u,B,v,d⟩ := eventually_prod_iff.mp r
  change ∀ᶠ j in V, A (x j) at u
  obtain ⟨j,m,t⟩ := ((big (∅,{Set.ofPred B})).and u).exists
  obtain ⟨y,f,g⟩ := miss j i
  exact g (d t (f _ (m.2 (by simp)) v))

def HasTarget (M : code.Rep X) (T : I → Ultrafilter X) (x : X) :=
  ∃ i, ∀ᶠ y in T i, Red (M.L x y)

theorem targetTest [Finite I] (H : Ultrafilter X) (T : I → Ultrafilter X) :
    (∀ᶠ x in H, HasTarget M T x) ↔ ∃ i, Red (first M H (T i)) := by
  constructor
  · intro hits
    obtain ⟨i,u⟩ := Ultrafilter.eventually_exists_iff.mp hits
    obtain ⟨x,v,w⟩ := (u.and (read M H (T i))).exists
    obtain ⟨y,a,c⟩ := (v.and w).exists
    exact ⟨i,c ▸ a⟩
  rintro ⟨i,r⟩
  exact (read M H (T i)).mono fun _ t ↦ ⟨i,t.mono fun _ e ↦ e.symm ▸ r⟩

/-- Each listed set belongs to a low probe and is an independent chain.
Membership in the ordinary region to be covered is tested by the same
list of low probes. -/
theorem activeRectangles [Nonempty X] (k : Blue b) (test : FourRectangles M b)
    (sep : ∀ H, AtEnd M b H → ¬ Silent M b H → ∃ P : SeparatedPair M b, P.H = H) :
    ∃ (U : Finset (SeparatedPair M b)) (F : Finset X) (S : ↥U → Set X),
      U.card ≤ 15 ∧ (∀ i, S i ∈ i.val.L ∧ Independent M (· ∈ S i)) ∧
      (∀ H, AtEnd M b H →
        ((∀ᶠ x in H, HasTarget M (fun i : ↥U ↦ i.val.L) x) ↔ ¬ Silent M b H)) ∧
      ∀ x, Extreme M F b x → HasTarget M (fun i : ↥U ↦ i.val.L) x →
        ∃ i, ∀ y ∈ S i, Red (M.L x y) := by
  classical
  obtain ⟨U,size,all⟩ := fifteenRectangles k test
  let T (i : ↥U) := i.val.L
  have live (H : Ultrafilter X) (p : ∀ᶠ x in H, HasTarget M T x) : ¬ Silent M b H := by
    obtain ⟨i,r⟩ := (targetTest H T).mp p
    exact fun no ↦ no _ i.val.lo r
  have cov (H) (h : AtEnd M b H) (a : ¬ Silent M b H) : ∃ i, Rectangle M H (T i) := by
    obtain ⟨P,rfl⟩ := sep H h a
    obtain ⟨Q,m,u⟩ := all P
    exact ⟨⟨Q,m⟩,u⟩
  obtain ⟨F,S,sm,v⟩ := uniformRectangles (HasTarget M T) T
    (fun H h p ↦ cov H h (live H p))
  have thin (i : ↥U) : ∃ B : Set X, B ∈ T i ∧ Independent M (· ∈ B) :=
    independentMember (betweenHits k i.val.hi i.val.lo i.val.left i.val.right).2
  choose B mem ind using thin
  refine ⟨U,F,fun i ↦ S i ∩ B i,size,fun i ↦ ⟨inter_mem (sm i) (mem i),
    fun x y a c ↦ ind i x y a.2 c.2⟩,fun H h ↦ ⟨live H,fun a ↦ ?_⟩,fun x h p ↦ ?_⟩
  · obtain ⟨i,r⟩ := cov H h a
    obtain ⟨A,u,D,d,g⟩ := eventually_prod_iff.mp r
    exact u.mono fun _ e ↦ ⟨i,d.mono fun _ t ↦ g e t⟩
  obtain ⟨i,g⟩ := v x h p
  exact ⟨i,fun y m ↦ g y m.1⟩


/-- When every probe belongs to a separated pair, a single finite
test suffices on the whole ordinary end. -/
theorem endRectangles [Nonempty X] (k : Blue b) (test : FourRectangles M b)
    (sep : ∀ H, AtEnd M b H → ∃ P : SeparatedPair M b, P.H = H) :
    ∃ (U : Finset (SeparatedPair M b)) (F : Finset X) (S : ↥U → Set X),
      U.card ≤ 15 ∧ (∀ i, S i ∈ i.val.L ∧ Independent M (· ∈ S i)) ∧
      ∀ x, Extreme M F b x → ∃ i, ∀ y ∈ S i, Red (M.L x y) := by
  classical
  obtain ⟨U,size,all⟩ := fifteenRectangles k test
  let T (i : ↥U) := i.val.L
  have cov (H) (h : AtEnd M b H) (_ : ∀ᶠ _x : X in H, True) : ∃ i, Rectangle M H (T i) := by
    obtain ⟨P,rfl⟩ := sep H h
    obtain ⟨Q,m,u⟩ := all P
    exact ⟨⟨Q,m⟩,u⟩
  obtain ⟨F,S,sm,v⟩ := uniformRectangles (fun _ ↦ True) T cov
  have thin (i : ↥U) : ∃ B : Set X, B ∈ T i ∧ Independent M (· ∈ B) :=
    independentMember (betweenHits k i.val.hi i.val.lo i.val.left i.val.right).2
  choose B mem ind using thin
  refine ⟨U,F,fun i ↦ S i ∩ B i,size,fun i ↦ ⟨inter_mem (sm i) (mem i),
    fun x y a c ↦ ind i x y a.2 c.2⟩,fun x h ↦ ?_⟩
  obtain ⟨i,g⟩ := v x h trivial
  exact ⟨i,fun y m ↦ g y m.1⟩

end RACatalog.S0N2.RA79.PairSamples
