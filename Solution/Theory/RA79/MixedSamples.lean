/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HighStar
public import Solution.Theory.RA79.PairSamples
public import Solution.Theory.RA79.UnsignedEnd

/-!
# Moving low neighbours and their blue return middles

The low probe may depend on the high point. Its marginal still obeys
the control rule for every bounded middle, including its own.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {P Q H K L W : Ultrafilter X} {a b : ℕ}

def Escapes (Q : Ultrafilter X) := ∀ x : X, ∀ᶠ y : X in Q, x ≠ y

theorem AtEnd.escapes (h : AtEnd M b H) (k : Blue b) : Escapes H := by
  intro x
  apply (h {x}).mono
  intro y f e
  have t := f x (Finset.mem_singleton_self _)
  rw [e,M.L_self] at t
  unfold Red at t
  unfold Blue at k
  omega

theorem rangeFirst (h : Escapes Q) (M : code.Rep X) (P : Ultrafilter X) :
    0 < first M P Q ∧ first M P Q < 5 := by
  obtain ⟨x,u⟩ := (read M P Q).exists
  obtain ⟨y,e,n⟩ := (u.and (h x)).exists
  rw [← e]
  exact ⟨Nat.pos_of_ne_zero (mt (M.eq_zero_iff x y).mp n),M.lt x y⟩

theorem AtEnd.colour (h : AtEnd M b H) (P : Ultrafilter X) :
    Red (first M P H) ∨ first M P H = b := by
  obtain ⟨x,u⟩ := (read M P H).exists
  obtain ⟨y,e,f⟩ := (u.and (h {x})).exists
  rw [← e]
  exact f x (Finset.mem_singleton_self _)

theorem upperBound (k : Blue b) (lo : AtEnd M (7 - b) L) (wl : Joint M W L b) :
    ∃ p, ∀ᶠ w in W, M.L w p = b := by
  classical
  obtain ⟨D,rfl,rfl,e⟩ := wl
  obtain ⟨u,_⟩ := e.exists
  have : Nonempty X := ⟨u.1⟩
  obtain ⟨F,t⟩ := uncovered M
  have good : ∀ᶠ v : X × X in D, ∃ p : ↥F, M.L v.1 p = b := by
    apply (e.and (pull (lo F))).mono
    rintro v ⟨w,f⟩
    obtain ⟨z,m,nw,nl⟩ := t v.1 v.2
    have lz := (flip M (br k) ((f z m).resolve_left nl)).trans (bd k)
    exact ⟨⟨z,m⟩,step M k w lz (mt (reverseRed M) nw)⟩
  obtain ⟨p,y⟩ := Ultrafilter.eventually_exists_iff.mp good
  exact ⟨p.val,y⟩

theorem aboveSample (k : Blue b) (bound : ∃ p, ∀ᶠ w in W, M.L w p = b)
    (hi : AtEnd M b K) (r : Red a) {x : X} (m : ∀ᶠ w in W, M.L x w = a)
    (s : ∀ᶠ y in K, M.L x y = a) : ∀ᶠ y in K, ∀ᶠ w in W, M.L y w = 7 - b := by
  obtain ⟨p,t⟩ := bound
  have ne : x ≠ p := by
    rintro rfl
    obtain ⟨w,d,e⟩ := (t.and m).exists
    exact rb r (br k) (e.symm.trans (flip M k d))
  obtain ⟨z,xz,pz⟩ := bracket M r k ne
  apply (s.and (hi {z})).mono
  rintro y ⟨xy,f⟩
  have zy := (f z (Finset.mem_singleton_self _)).resolve_left (comparable M r xz xy)
  apply (t.and m).mono
  rintro w ⟨wp,xw⟩
  exact flip M k (step M k (step M k wp pz (comparable M r xw xz)) zy
    (comparable M r xw xy))

theorem aboveFirst (k : Blue b) (bound : ∃ p, ∀ᶠ w in W, M.L w p = b)
    (hi : AtEnd M b K) (r : Red (first M P W)) (s : first M P W = first M P K) :
    first M K W = 7 - b := by
  obtain ⟨x,m,d⟩ := ((read M P W).and (read M P K)).exists
  rw [← s] at d
  obtain ⟨_,u,v⟩ := ((aboveSample k bound hi r m d).and (read M K W)).exists
  obtain ⟨_,e,f⟩ := (u.and v).exists
  exact f.symm.trans e

/-- All comparisons share a low marginal chosen after the high sample. -/
structure Mixed (M : code.Rep X) (H L W : Ultrafilter X) (b a : ℕ) : Prop where
  lo : AtEnd M (7 - b) L
  hl : Joint M H L a
  hw : Joint M H W b
  wl : Joint M W L b
  below : ∀ T : Ultrafilter X, (∃ p, ∀ᶠ w in T, M.L w p = 7 - b) →
    first M H T = a → first M L T = b

theorem Mixed.bounds (k : Blue b) (hi : AtEnd M b H) (r : Mixed M H L W b a) :
    (∃ p, ∀ᶠ w in W, M.L w p = b) ∧ (∃ p, ∀ᶠ w in W, M.L w p = 7 - b) := by
  refine ⟨upperBound k r.lo r.wl,upperBound (br k) (by rwa [bd k]) ?_⟩
  have t := r.hw.reverse
  rwa [show code.conv b = 7 - b by rcases k with rfl|rfl <;> decide] at t

theorem Mixed.escapes (k : Blue b) (hi : AtEnd M b H) (r : Mixed M H L W b a) :
    Escapes W := by
  obtain ⟨D,e,rfl,s⟩ := r.hw
  subst H
  intro x
  apply (s.and (pull (hi {x}))).mono
  rintro y ⟨d,f⟩ eq
  rw [← eq] at d
  have h := f x (Finset.mem_singleton_self _)
  rw [flip M k d] at h
  unfold Red at h
  unfold Blue at k
  omega

/-- The existence of one signed low companion for each high sample
suffices, including for a prescribed sign. -/
theorem mixed (H : Ultrafilter X) (k : Blue b) (r : Red a) :
    ∃ L W, Mixed M H L W b a := by
  classical
  have available (x : X) : ∃ K : Ultrafilter X, AtEnd M (7 - b) K ∧ ∀ᶠ y in K, M.L x y = a := by
    obtain ⟨P,f,e⟩ := UnsignedEnd.extremeProbe (M := M) (br k) r x
    exact ⟨(PageCover.Probe.U X).map P.val,fun E ↦ f E,
      (EndColumn.read P x).mono fun _ t ↦ t.trans e⟩
  choose K far sign using available
  let D := H.bind fun x ↦ (K x).map fun y ↦ (x,y)
  have fst : D.map Prod.fst = H := by
    apply Ultrafilter.ext
    intro s
    change (∀ᶠ x in H, ∀ᶠ _ : X in K x, x ∈ s) ↔ ∀ᶠ x in H, x ∈ s
    simp
  have e : ∀ᶠ u : X × X in D, M.L u.1 u.2 = a := by
    change ∀ᶠ x in H, ∀ᶠ y in K x, M.L x y = a
    exact Eventually.of_forall sign
  have bridge (u : X × X) : ∃ w, M.L u.1 u.2 = a → M.L u.1 w = b ∧ M.L w u.2 = b := by
    by_cases h : M.L u.1 u.2 = a
    · obtain ⟨w,d,g⟩ := middle M k (show Red (M.L u.1 u.2) by rw [h]; exact r)
      exact ⟨w,fun _ ↦ ⟨d,g⟩⟩
    exact ⟨u.1,fun t ↦ (h t).elim⟩
  choose w good using bridge
  refine ⟨D.map Prod.snd,D.map w,?_,
    fst ▸ ofMaps D Prod.fst Prod.snd e,?_,ofMaps D w Prod.snd
      (e.mono fun u t ↦ (good u t).2),?_⟩
  · intro E
    change ∀ᶠ x in H, ∀ᶠ y in K x, Extreme M E (7 - b) y
    exact Eventually.of_forall fun x ↦ far x E
  · rw [← fst]
    exact ofMaps D Prod.fst w (e.mono fun u t ↦ (good u t).1)
  intro T bound eq
  have g := read M H T
  rw [eq] at g
  have low : ∀ᶠ y in D.map Prod.snd, ∀ᶠ z in T, M.L y z = b := by
    change ∀ᶠ x in H, ∀ᶠ y in K x, ∀ᶠ z in T, M.L y z = b
    exact g.mono fun x h ↦ by
      simpa only [bd k] using aboveSample (br k) bound (far x) r h (sign x)
  obtain ⟨_,d,f⟩ := (low.and (read M (D.map Prod.snd) T)).exists
  obtain ⟨_,u,v⟩ := (d.and f).exists
  exact v.symm.trans u

end RACatalog.S0N2.RA79.PairSamples
