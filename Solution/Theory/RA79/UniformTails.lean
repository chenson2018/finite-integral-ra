/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.RectangleCover
public import Solution.Theory.RA79.TailIteration

/-!
# Entire signed tails covered by fixed red rectangles

If every conditional low companion at a given sign has a red rectangle
to one of the listed high probes, the sets on the high side can be
fixed simultaneously before the first ordinary point is sampled.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X I : Type*} {M : code.Rep X} {b a : ℕ} {H : Ultrafilter X}

private theorem tailTest (k : Blue b) (r : Red a) (P : X → Prop) (x : X)
    (fail : ¬ ∃ t, M.L x t = a ∧ ∀ y, M.L x y = a → M.L t y = 7 - b → P y) :
    ∃ K : Ultrafilter X, AtEnd M (7 - b) K ∧
      ∀ᶠ y in K, M.L x y = a ∧ ¬ P y := by
  classical
  push Not at fail
  have pick (F : Finset X) : ∃ y, Extreme M F (7 - b) y ∧ M.L x y = a ∧ ¬ P y := by
    obtain ⟨t,xt,s⟩ := IndependentCut.signedThreshold (M := M) (br k) x r F
    obtain ⟨y,u,v,w⟩ := fail t xt
    exact ⟨y,s y u v,u,w⟩
  choose y far sign using pick
  let D := Ultrafilter.of (atTop : Filter (Finset X))
  refine ⟨D.map y,fun F ↦ ?_,show ∀ᶠ j in D, M.L x (y j) = a ∧ ¬ P (y j) from
    Eventually.of_forall sign⟩
  have big : ∀ᶠ j in D, F ≤ j := (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
  exact big.mono fun j m p u ↦ far j p (m u)

theorem uniformTails (k : Blue b) (r : Red a) (T : I → Ultrafilter X)
    (hit : ∀ N W, Mixed M H N W b a → ∃ i, Rectangle M (T i) N) :
    ∃ S : I → Set X, (∀ i, S i ∈ T i) ∧ ∀ᶠ x in H, ∃ t, M.L x t = a ∧
      ∀ y, M.L x y = a → M.L t y = 7 - b → ∃ i, ∀ z ∈ S i, Red (M.L z y) := by
  classical
  by_contra fail
  let J := Finset (Set X)
  let S (j : J) (i : I) : Set X := {z | ∀ A ∈ j, A ∈ T i → z ∈ A}
  have mem (j : J) (i : I) : S j i ∈ T i := by
    apply (eventually_all_finset j).mpr
    intro A _
    by_cases e : A ∈ T i
    · exact (show ∀ᶠ z in T i, z ∈ A from e).mono fun _ t _ ↦ t
    exact Eventually.of_forall fun _ t ↦ (e t).elim
  let P (j : J) (y : X) := ∃ i, ∀ z ∈ S j i, Red (M.L z y)
  have bad (j : J) : ∀ᶠ x in H, ¬ ∃ t, M.L x t = a ∧
      ∀ y, M.L x y = a → M.L t y = 7 - b → P j y :=
    Ultrafilter.eventually_not.mpr fun t ↦ fail ⟨S j,mem j,t⟩
  let good (j : J) (x : X) (K : Ultrafilter X) :=
    AtEnd M (7 - b) K ∧ ∀ᶠ y in K, M.L x y = a ∧ ¬ P j y
  have targets (j : J) (x : X) : ∃ K, (∃ L, good j x L) → good j x K := by
    by_cases h : ∃ L, good j x L
    · exact ⟨h.choose,fun _ ↦ h.choose_spec⟩
    exact ⟨H,fun t ↦ (h t).elim⟩
  choose K useK using targets
  have ok (j : J) : ∀ᶠ x in H, good j x (K j x) :=
    (bad j).mono fun x f ↦ useK j x (tailTest k r (P j) x f)
  let V := Ultrafilter.of (atTop : Filter J)
  let D := V.bind fun j ↦ H.bind fun x ↦ (K j x).map fun y ↦ (x,y)
  let N := D.map Prod.snd
  have fst : D.map Prod.fst = H := by
    apply Ultrafilter.ext
    intro A
    change (∀ᶠ _j in V, ∀ᶠ x in H, ∀ᶠ _ : X in K _j x, x ∈ A) ↔ ∀ᶠ x in H, x ∈ A
    simp
  have e : ∀ᶠ p : X × X in D, M.L p.1 p.2 = a := by
    change ∀ᶠ j in V, ∀ᶠ x in H, ∀ᶠ y in K j x, M.L x y = a
    exact Eventually.of_forall fun j ↦ (ok j).mono fun _ t ↦ t.2.mono fun _ u ↦ u.1
  have contact : Joint M H N a := ⟨D,fst,rfl,e⟩
  obtain ⟨W,h,w⟩ := contact.witness (a := b) (b := 7 - b)
    (by change b < 5; unfold Blue at k; omega) (by change 7 - b < 5; unfold Blue at k; omega)
    (by rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide)
  have rev := w.reverse
  rw [show code.conv (7 - b) = b by rcases k with rfl|rfl <;> decide] at rev
  have mix : Mixed M H N W b a := by
    refine ⟨fun F ↦ ?_,contact,h,rev,fun U bound eq ↦ ?_⟩
    · change ∀ᶠ j in V, ∀ᶠ x in H, ∀ᶠ y in K j x, Extreme M F (7 - b) y
      exact Eventually.of_forall fun j ↦ (ok j).mono fun _ t ↦ t.1 F
    have g := read M H U
    rw [eq] at g
    have lo : ∀ᶠ y in N, ∀ᶠ z in U, M.L y z = b := by
      change ∀ᶠ j in V, ∀ᶠ x in H, ∀ᶠ y in K j x, ∀ᶠ z in U, M.L y z = b
      refine Eventually.of_forall fun j ↦ (g.and (ok j)).mono fun x t ↦ ?_
      simpa only [bd k] using aboveSample (br k) bound t.2.1 r t.1 (t.2.2.mono fun _ u ↦ u.1)
    obtain ⟨_,d,f⟩ := (lo.and (read M N U)).exists
    obtain ⟨_,u,v⟩ := (d.and f).exists
    exact v.symm.trans u
  obtain ⟨i,rect⟩ := hit N W mix
  obtain ⟨A,u,B,v,cross⟩ := eventually_prod_iff.mp rect
  have big : ∀ᶠ j in V, ({Set.ofPred A} : J) ≤ j :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  change ∀ᶠ j in V, ∀ᶠ x in H, ∀ᶠ y in K j x, B y at v
  obtain ⟨j,m,d⟩ := (big.and v).exists
  obtain ⟨x,g,p⟩ := ((ok j).and d).exists
  obtain ⟨y,s,t⟩ := (g.2.and p).exists
  exact s.2 ⟨i,fun z l ↦ cross (l (Set.ofPred A) (m (Finset.mem_singleton_self _)) u) t⟩

theorem Rectangle.swap {P Q : Ultrafilter X} (h : Rectangle M P Q) :
    Rectangle M Q P := by
  obtain ⟨A,u,B,v,cross⟩ := eventually_prod_iff.mp h
  exact eventually_prod_iff.mpr ⟨B,v,A,u,by intro x g y f; exact reverseRed M (cross f g)⟩

/-- The probes are fixed independently of the sign and the first probe H.
Their member sets may depend on those two choices. -/
theorem sixtyTailPartners [Nonempty X] (k : Blue b) (rule : StairRule M (7 - b)) :
    ∃ F : Finset (SeparatedPair M (7 - b)), F.card ≤ 60 ∧
      ∀ (H : Ultrafilter X) (a : ℕ), Red a →
        (∀ N W, Mixed M H N W b a → ∃ P : SeparatedPair M (7 - b), P.H = N) →
        ∃ S : ↥F → Set X, (∀ i, S i ∈ i.val.L) ∧ ∀ᶠ x in H, ∃ t, M.L x t = a ∧
          ∀ y, M.L x y = a → M.L t y = 7 - b → ∃ i, ∀ z ∈ S i, Red (M.L z y) := by
  obtain ⟨F,size,cov⟩ := sixtyPartners (br k) rule
  refine ⟨F,size,fun H a r sep ↦ uniformTails k r (fun i : ↥F ↦ i.val.L) ?_⟩
  intro N W m
  obtain ⟨P,rfl⟩ := sep N W m
  obtain ⟨Q,q,u⟩ := cov P
  exact ⟨⟨Q,q⟩,u.swap⟩

end RACatalog.S0N2.RA79.PairSamples
