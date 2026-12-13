/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MixedSamples

/-!
# Conditional companions with actual choices at a sample

After a finite family of comparison columns has been fixed, a generic
parent point can retain its actual target and middle. Their ordered
labels to these columns agree with the labels of their marginals.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {H L W : Ultrafilter X} {b d : ℕ}

/-- The chord from H to L has label d and the two steps through W have label b. -/
def JointPath (M : code.Rep X) (H L W : Ultrafilter X) (d b : ℕ) :=
  ∃ D : Ultrafilter (X × X × X), D.map Prod.fst = H ∧
    D.map (fun p ↦ p.2.1) = L ∧ D.map (fun p ↦ p.2.2) = W ∧
    ∀ᶠ p : X × X × X in D,
      M.L p.1 p.2.1 = d ∧ M.L p.1 p.2.2 = b ∧ M.L p.2.2 p.2.1 = b

theorem JointPath.ofMaps {Y : Type*} (D : Ultrafilter Y) (x y z : Y → X)
    (e : ∀ᶠ i in D, M.L (x i) (y i) = d ∧ M.L (x i) (z i) = b ∧ M.L (z i) (y i) = b) :
    JointPath M (D.map x) (D.map y) (D.map z) d b :=
  ⟨D.map (fun i ↦ (x i, y i, z i)), Ultrafilter.map_map _ _ _,
    Ultrafilter.map_map _ _ _, Ultrafilter.map_map _ _ _, e⟩

theorem Joint.path (j : Joint M H L d) (lt : b < code.k) (ok : code.cyc b b d = true) :
    ∃ W, JointPath M H L W d b := by
  classical
  obtain ⟨D,rfl,rfl,f⟩ := j
  have available (p : X × X) :
      ∃ z, M.L p.1 p.2 = d → M.L p.1 z = b ∧ M.L z p.2 = b := by
    by_cases h : M.L p.1 p.2 = d
    · obtain ⟨z,t⟩ := M.wit p.1 p.2 b b lt lt (by rwa [h])
      exact ⟨z,fun _ ↦ t⟩
    exact ⟨p.1,fun e ↦ (h e).elim⟩
  choose z g using available
  exact ⟨D.map z,JointPath.ofMaps D Prod.fst Prod.snd z (f.mono fun p t ↦ ⟨t,g p t⟩)⟩

theorem JointPath.sample (j : JointPath M H L W d b) {p q r : X → Prop}
    (u : ∀ᶠ x in H, p x) (v : ∀ᶠ y in L, q y) (w : ∀ᶠ z in W, r z) :
    ∃ x y z, p x ∧ q y ∧ r z ∧ M.L x y = d ∧ M.L x z = b ∧ M.L z y = b := by
  obtain ⟨D,rfl,rfl,rfl,t⟩ := j
  obtain ⟨a,f,g,h,e⟩ := ((pull u).and ((pull v).and ((pull w).and t))).exists
  exact ⟨_,_,_,f,g,h,e⟩

theorem JointPath.sides (j : JointPath M H L W d b) :
    Joint M H L d ∧ Joint M H W b ∧ Joint M W L b := by
  obtain ⟨D,rfl,rfl,rfl,t⟩ := j
  exact ⟨PairSamples.ofMaps D _ _ (t.mono fun _ u ↦ u.1),
    PairSamples.ofMaps D _ _ (t.mono fun _ u ↦ u.2.1),
    PairSamples.ofMaps D _ _ (t.mono fun _ u ↦ u.2.2)⟩

/-- Sample the two endpoints in order and then the prescribed separator.
Its samples can vary even after both endpoints have been fixed. -/
theorem JointPath.ofSeparator (k : Blue b) (hl : first M H L = d)
    (hw : first M H W = b) (lw : first M L W = 7 - b) : JointPath M H L W d b := by
  refine ⟨H.bind (fun x ↦ L.bind fun y ↦ W.map fun z ↦ (x,y,z)),?_,?_,?_,?_⟩
  · apply Ultrafilter.ext
    intro s
    change (∀ᶠ x in H, ∀ᶠ _ : X in L, ∀ᶠ _ : X in W, x ∈ s) ↔ ∀ᶠ x in H, x ∈ s
    simp
  · apply Ultrafilter.ext
    intro s
    change (∀ᶠ _ : X in H, ∀ᶠ y in L, ∀ᶠ _ : X in W, y ∈ s) ↔ ∀ᶠ y in L, y ∈ s
    simp
  · apply Ultrafilter.ext
    intro s
    change (∀ᶠ _ : X in H, ∀ᶠ _ : X in L, ∀ᶠ z in W, z ∈ s) ↔ ∀ᶠ z in W, z ∈ s
    simp
  change ∀ᶠ x in H, ∀ᶠ y in L, ∀ᶠ z in W, M.L x y = d ∧ M.L x z = b ∧ M.L z y = b
  apply ((read M H L).and (read M H W)).mono
  rintro x ⟨a,c⟩
  apply (a.and (read M L W)).mono
  rintro y ⟨e,g⟩
  exact (c.and g).mono fun _ t ↦ ⟨e.trans hl,t.1.trans hw,
    (flip M (br k) (t.2.trans lw)).trans (bd k)⟩

/-- A mixed return for which the target and middle can be retained
at a generic sample of the parent. -/
structure Conditional (M : code.Rep X) (H L W : Ultrafilter X) (b d : ℕ) : Prop where
  mixed : Mixed M H L W b d
  late : ∀ F : Finset (Ultrafilter X), ∀ᶠ x in H, ∃ U V,
    AtEnd M (7 - b) U ∧ Escapes V ∧ first M (pure x) U = d ∧ first M (pure x) V = b ∧
    Joint M V U b ∧ ∀ T ∈ F, first M (pure x) T = first M H T ∧
      first M U T = first M L T ∧ first M V T = first M W T
  path : JointPath M H L W d b

theorem firstPureOfEventually {x : X} (h : ∀ᶠ y in L, M.L x y = d) :
    first M (pure x) L = d := by
  have t : ∀ᶠ y in L, M.L x y = first M (pure x) L := read M (pure x) L
  obtain ⟨_,u,v⟩ := (t.and h).exists
  exact u.symm.trans v

/-- Agreement on a fixed column passes to a generic member of a moving family. -/
theorem firstBind (M : code.Rep X) (H : Ultrafilter X) (U : X → Ultrafilter X)
    (T : Ultrafilter X) : ∀ᶠ x in H, first M (U x) T = first M (H.bind U) T := by
  have t : ∀ᶠ x in H, ∀ᶠ y in U x, ∀ᶠ z in T, M.L y z = first M (H.bind U) T :=
    read M (H.bind U) T
  apply t.mono
  intro x hx
  obtain ⟨_,p,q⟩ := ((read M (U x) T).and hx).exists
  obtain ⟨_,u,v⟩ := (p.and q).exists
  exact u.symm.trans v

theorem Joint.escapesLeft (h : Joint M W L b) (k : Blue b) (lo : AtEnd M (7 - b) L) :
    Escapes W := by
  obtain ⟨D,rfl,rfl,e⟩ := h
  intro x
  apply (e.and (pull (lo {x}))).mono
  rintro u ⟨v,t⟩ w
  have g := t x (Finset.mem_singleton_self _)
  rw [w,v] at g
  unfold Red at g
  unfold Blue at k
  omega

/-- It suffices to retain actual choices. The bounded-middle rule follows
by asking for agreement on the one column under consideration. -/
theorem conditionalOfLate (k : Blue b) (r : Red d) (lo : AtEnd M (7 - b) L)
    (path : JointPath M H L W d b)
    (late : ∀ F : Finset (Ultrafilter X), ∀ᶠ x in H, ∃ U V,
      AtEnd M (7 - b) U ∧ Escapes V ∧ first M (pure x) U = d ∧ first M (pure x) V = b ∧
      Joint M V U b ∧ ∀ T ∈ F, first M (pure x) T = first M H T ∧
        first M U T = first M L T ∧ first M V T = first M W T) :
    Conditional M H L W b d := by
  obtain ⟨hl,hw,wl⟩ := path.sides
  refine ⟨⟨lo,hl,hw,wl,?_⟩,late,path⟩
  intro T bound ht
  obtain ⟨x,U,_,far,_,xu,_,_,agree⟩ := (late {T}).exists
  obtain ⟨xt,ut,_⟩ := agree T (Finset.mem_singleton_self _)
  have e := xt.trans ht
  have a := aboveFirst (br k) bound far (e.symm ▸ r : Red (first M (pure x) T))
    (e.trans xu.symm)
  exact ut.symm.trans (a.trans (bd k))

/-- Keep the chosen target family and construct the return middle. -/
theorem conditionalOfTargets (H : Ultrafilter X) (k : Blue b) (r : Red d)
    (U : X → Ultrafilter X) (lo : ∀ᶠ x in H, AtEnd M (7 - b) (U x))
    (hit : ∀ᶠ x in H, ∀ᶠ y in U x, M.L x y = d) :
    ∃ W, Conditional M H (H.bind U) W b d := by
  classical
  have pick (x y : X) : ∃ w, M.L x y = d → M.L x w = b ∧ M.L w y = b := by
    by_cases h : M.L x y = d
    · obtain ⟨w,s,t⟩ := middle M k (show Red (M.L x y) by rwa [h])
      exact ⟨w,fun _ ↦ ⟨s,t⟩⟩
    exact ⟨x,fun t ↦ (h t).elim⟩
  choose w good using pick
  let V := fun x ↦ (U x).map (w x)
  let D := H.bind fun x ↦ (U x).map fun y ↦ (x,y)
  have fst : D.map Prod.fst = H := by
    apply Ultrafilter.ext
    intro s
    change (∀ᶠ x in H, ∀ᶠ _ : X in U x, x ∈ s) ↔ ∀ᶠ x in H, x ∈ s
    simp
  have both : ∀ᶠ p : X × X in D, M.L p.1 (w p.1 p.2) = b ∧ M.L (w p.1 p.2) p.2 = b :=
    hit.mono fun x t ↦ t.mono fun y h ↦ good x y h
  refine ⟨H.bind V,conditionalOfLate k r ?_ ?_ ?_⟩
  · intro E
    exact lo.mono fun _ f ↦ f E
  · have chord : ∀ᶠ p : X × X in D, M.L p.1 p.2 = d := hit
    have a := JointPath.ofMaps D Prod.fst Prod.snd (fun p ↦ w p.1 p.2) (chord.and both)
    rw [fst] at a
    exact a
  intro F
  have agree : ∀ᶠ x in H, ∀ T ∈ F, first M (pure x) T = first M H T ∧
      first M (U x) T = first M (H.bind U) T ∧ first M (V x) T = first M (H.bind V) T :=
    (eventually_all_finset F).mpr fun T _ ↦
      ((read M H T).mono fun _ h ↦ firstPureOfEventually h).and
        ((firstBind M H U T).and (firstBind M H V T))
  apply (lo.and (hit.and agree)).mono
  rintro x ⟨far,h,t⟩
  have joint : Joint M (V x) (U x) b := by
    have a := ofMaps (U x) (w x) id (h.mono fun y e ↦ (good x y e).2)
    rwa [Ultrafilter.map_id] at a
  exact ⟨U x,V x,far,joint.escapesLeft k far,firstPureOfEventually h,
    firstPureOfEventually (h.mono fun y e ↦ (good x y e).1),joint,t⟩

theorem conditional (H : Ultrafilter X) (k : Blue b) (r : Red d) :
    ∃ L W, Conditional M H L W b d := by
  classical
  have available (x : X) : ∃ U : Ultrafilter X, AtEnd M (7 - b) U ∧ ∀ᶠ y in U, M.L x y = d := by
    obtain ⟨P,f,e⟩ := UnsignedEnd.extremeProbe (M := M) (br k) r x
    exact ⟨(PageCover.Probe.U X).map P.val,fun E ↦ f E,
      (EndColumn.read P x).mono fun _ t ↦ t.trans e⟩
  choose U far sign using available
  exact ⟨H.bind U,conditionalOfTargets H k r U (Eventually.of_forall far)
    (Eventually.of_forall sign)⟩

theorem conditionalOfFirst (k : Blue b) (r : Red d) (lo : AtEnd M (7 - b) L)
    (e : first M H L = d) : ∃ W, Conditional M H L W b d := by
  have h := read M H L
  rw [e] at h
  have f := conditionalOfTargets H k r (fun _ ↦ L) (Eventually.of_forall fun _ ↦ lo) h
  have g : H.bind (fun _ ↦ L) = L := by
    apply Ultrafilter.ext
    intro s
    change (∀ᶠ _ : X in H, ∀ᶠ y in L, y ∈ s) ↔ ∀ᶠ y in L, y ∈ s
    simp
  rwa [g] at f

/-- For an ordered hit the target is already fixed. The blue sides of a
prescribed return may have independent couplings. -/
theorem mixedOfFirst (k : Blue b) (r : Red d) (lo : AtEnd M (7 - b) L)
    (hl : first M H L = d) (hw : Joint M H W b) (wl : Joint M W L b) :
    Mixed M H L W b d := by
  refine ⟨lo,hl ▸ separate M H L,hw,wl,?_⟩
  intro T bound ht
  exact (aboveFirst (br k) bound lo (ht.symm ▸ r : Red (first M H T))
    (ht.trans hl.symm)).trans (bd k)

theorem conditionalOfSeparator (k : Blue b) (r : Red d) (lo : AtEnd M (7 - b) L)
    (hl : first M H L = d) (hw : first M H W = b) (lw : first M L W = 7 - b) :
    Conditional M H L W b d := by
  have path := JointPath.ofSeparator k hl hw lw
  have wl := path.sides.2.2
  refine conditionalOfLate k r lo path ?_
  intro F
  apply ((read M H L).and ((read M H W).and
    ((eventually_all_finset F).mpr fun T _ ↦ read M H T))).mono
  rintro x ⟨u,v,t⟩
  exact ⟨L,W,lo,wl.escapesLeft k lo,(firstPureOfEventually u).trans hl,
    (firstPureOfEventually v).trans hw,wl,fun T m ↦ ⟨firstPureOfEventually (t T m),rfl,rfl⟩⟩

end RACatalog.S0N2.RA79.PairSamples
