/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ThreeHits
public import Solution.Theory.RA79.PairSamples

/-!
# Four high probes hit every high support

The four can be chosen before the target and can be sampled jointly
as a red star. The three points other than one leaf hit every target
except possibly the support of the centre itself.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal UnsignedEnd
variable {X : Type*} {M : code.Rep X} {b : ℕ}

def AtEnd (M : code.Rep X) (b : ℕ) (Q : Ultrafilter X) : Prop :=
  ∀ E : Finset X, ∀ᶠ x in Q, Extreme M E b x

/-- Any ultrafilter at this end has the same red support as a probe
indexed by finite tests of ordinary points. -/
theorem AtEnd.support {Q : Ultrafilter X} (h : AtEnd M b Q) :
    ∃ i : Index M b, ∀ x, i.val x ↔ ∀ᶠ y in Q, Red (M.L x y) := by
  let S (x : X) := ∀ᶠ y in Q, Red (M.L x y)
  have good (x : X) : ∀ᶠ y in Q, S x ↔ Red (M.L x y) := by
    by_cases p : S x
    · exact (show ∀ᶠ y in Q, Red (M.L x y) from p).mono fun _ r ↦ iff_of_true p r
    exact (Ultrafilter.eventually_not.mpr p).mono fun _ n ↦ iff_of_false p n
  have one (F : Finset X) : ∃ y, Extreme M F b y ∧ ∀ x ∈ F, S x ↔ Red (M.L x y) :=
    ((h F).and ((eventually_all_finset _).mpr fun x _ ↦ good x)).exists
  choose f hi eq using one
  let H : Probe M := ⟨f⟩
  have farH : Far H b := fun F ↦ (large F).mono fun j sub x m ↦ hi j x (sub m)
  refine ⟨⟨H.support,H,farH,rfl⟩,fun x ↦ ?_⟩
  have t : ∀ᶠ i in U X, S x ↔ Red (M.L x (H.val i)) :=
    (large {x}).mono fun i sub ↦ eq i x (sub (Finset.mem_singleton_self _))
  exact ⟨fun hit ↦ by obtain ⟨_,a,c⟩ := (t.and hit).exists; exact a.mpr c,
    fun a ↦ t.mono fun _ c ↦ c.mp a⟩

/-- One joint choice at this end. Row 0 is the centre. -/
theorem fourAtEnd [Nonempty X] (k : Blue b) :
    ∃ D : Ultrafilter (Fin 4 → X),
      (∀ j, AtEnd M b (D.map fun r ↦ r j)) ∧
      (∀ᶠ r : Fin 4 → X in D, M.L (r 0) (r 1) = 1 ∧ M.L (r 0) (r 2) = 2 ∧ Red (M.L (r 3) (r 0))) ∧
      ∀ Q, AtEnd M b Q → ∃ j, Red (first M (D.map fun r ↦ r j) Q) ∧
        (j = 3 → ∀ x, (∀ᶠ y in Q, Red (M.L x y)) ↔
          ∀ᶠ r : Fin 4 → X in D, Red (M.L x (r 0))) := by
  classical
  let I := Finset X × Finset (Index M b)
  let g := target (M := M) k (.inl rfl) (Classical.arbitrary X)
  have trial (i : I) : ∃ r : Fin 4 → X, (∀ j, Extreme M i.1 b (r j)) ∧
      (M.L (r 0) (r 1) = 1 ∧ M.L (r 0) (r 2) = 2 ∧ Red (M.L (r 3) (r 0))) ∧
      ∀ q ∈ i.2, ∃ j, q.val (r j) ∧ (j = 3 → ∀ x ∈ i.1, q.val x ↔ Red (M.L x (r 0))) := by
    let F := insert g i.2
    have : Nonempty (↥F) := ⟨⟨g,Finset.mem_insert_self _ _⟩⟩
    obtain ⟨a,t,u,v,w,ht,hu,hv,hw,ta,tu,uv,uw,old,hits⟩ :=
      highStar k (P := fun x : ↥F ↦ pick x.val) (fun x ↦ far x.val) i.1
    let r : Fin 4 → X := fun j ↦ if j = 0 then u else if j = 1 then v else if j = 2 then w else t
    refine ⟨r,fun j ↦ ?_,⟨uv,uw,tu⟩,fun q m ↦ ?_⟩
    · dsimp only [r]
      split
      · exact hu
      split
      · exact hv
      split
      · exact hw
      exact ht
    rw [← picked q]
    rcases hits ⟨q,Finset.mem_insert_of_mem m⟩ with e|e|e|e
    · rw [show (pick q).support = (pick a.val).support from e]
      exact ⟨3,ta,fun _ ↦ old⟩
    · exact ⟨0,e,fun h ↦ (by decide : (0 : Fin 4) ≠ 3) h |>.elim⟩
    · exact ⟨1,e,fun h ↦ (by decide : (1 : Fin 4) ≠ 3) h |>.elim⟩
    exact ⟨2,e,fun h ↦ (by decide : (2 : Fin 4) ≠ 3) h |>.elim⟩
  choose r hi star hit using trial
  let V := Ultrafilter.of (atTop : Filter I)
  have big (i : I) : ∀ᶠ j in V, i ≤ j :=
    (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)
  refine ⟨V.map r,fun j E ↦ ?_,?_,fun Q h ↦ ?_⟩
  · exact (big (E,∅)).mono fun i sub x m ↦ hi i j x (sub.1 m)
  · change ∀ᶠ i in V, M.L (r i 0) (r i 1) = 1 ∧ M.L (r i 0) (r i 2) = 2 ∧ Red (M.L (r i 3) (r i 0))
    exact Eventually.of_forall star
  obtain ⟨q,e⟩ := h.support
  have pickOne : ∀ᶠ i in V, ∃ j, q.val (r i j) ∧
      (j = 3 → ∀ x ∈ i.1, q.val x ↔ Red (M.L x (r i 0))) :=
    (big (∅,{q})).mono fun i sub ↦ hit i q (sub.2 (Finset.mem_singleton_self _))
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp pickOne
  have lab : ∀ᶠ i in V, ∀ᶠ y in Q, M.L (r i j) y =
      first M ((V.map r).map fun s ↦ s j) Q := by
    have l := read M ((V.map r).map (fun s : Fin 4 → X ↦ s j)) Q
    exact l
  obtain ⟨i,m,l⟩ := (hj.and lab).exists
  obtain ⟨_,u,v⟩ := (((e _).mp m.1).and l).exists
  refine ⟨j,v ▸ u,fun eq x ↦ ?_⟩
  have key : ∀ᶠ i in V, q.val x ↔ Red (M.L x (r i 0)) :=
    (hj.and (big ({x},∅))).mono fun _ h ↦ h.1.2 eq x (h.2.1 (Finset.mem_singleton_self _))
  rw [← e x]
  change q.val x ↔ ∀ᶠ i in V, Red (M.L x (r i 0))
  exact ⟨fun a ↦ key.mono fun _ t ↦ t.mp a,fun a ↦ by
    obtain ⟨_,w,m⟩ := (key.and a).exists
    exact w.mpr m⟩

end RACatalog.S0N2.RA79.PairSamples
