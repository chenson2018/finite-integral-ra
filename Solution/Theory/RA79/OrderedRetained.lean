/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Retained

/-!
# Conditional returns with a fixed target

On an ordered hit the same target probe can be used at every generic
parent point. Only the middle probe depends on that point.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {H L : Ultrafilter X} {b d : ℕ}

theorem genericRow (M : code.Rep X) (H : Ultrafilter X) (F : List (Ultrafilter X)) :
    ∀ᶠ x in H, ∀ T ∈ F, first M (pure x) T = first M H T := by
  classical
  have g : ∀ᶠ x in H, ∀ T ∈ F.toFinset, first M (pure x) T = first M H T :=
    (eventually_all_finset _).mpr fun T _ ↦
      (read M H T).mono fun _ h ↦ firstPureOfEventually h
  simpa only [List.mem_toFinset] using g

theorem orderedRetained (k : Blue b) (r : Red d) (lo : AtEnd M (7 - b) L)
    (e : first M H L = d) : ∃ W, Conditional M H L W b d ∧
      ∀ F : List (Ultrafilter X), ∀ᶠ x in H, ∃ V, Retained M H L W (pure x) L V b d F := by
  classical
  have pick (x y : X) : ∃ w, M.L x y = d → M.L x w = b ∧ M.L w y = b := by
    by_cases h : M.L x y = d
    · obtain ⟨w,s,t⟩ := middle M k (show Red (M.L x y) by rwa [h])
      exact ⟨w,fun _ ↦ ⟨s,t⟩⟩
    exact ⟨x,fun t ↦ (h t).elim⟩
  choose w good using pick
  let V := fun x ↦ L.map (w x)
  let D := H.bind fun x ↦ L.map fun y ↦ (x,y)
  have fst : D.map Prod.fst = H := by
    apply Ultrafilter.ext
    intro s
    change (∀ᶠ x in H, ∀ᶠ _ : X in L, x ∈ s) ↔ ∀ᶠ x in H, x ∈ s
    simp
  have snd : D.map Prod.snd = L := by
    apply Ultrafilter.ext
    intro s
    change (∀ᶠ _ : X in H, ∀ᶠ y in L, y ∈ s) ↔ ∀ᶠ y in L, y ∈ s
    simp
  have hit := read M H L
  rw [e] at hit
  have chord : ∀ᶠ p : X × X in D, M.L p.1 p.2 = d := hit
  have path : JointPath M H L (H.bind V) d b := by
    have a := JointPath.ofMaps D Prod.fst Prod.snd (fun p ↦ w p.1 p.2)
      (chord.mono fun p h ↦ ⟨h,good p.1 p.2 h⟩)
    rw [fst,snd] at a
    exact a
  have retain (F : List (Ultrafilter X)) :
      ∀ᶠ x in H, ∃ U, Retained M H L (H.bind V) (pure x) L U b d F := by
    have agree : ∀ᶠ x in H, ∀ T ∈ F.toFinset, first M (V x) T = first M (H.bind V) T :=
      (eventually_all_finset _).mpr fun T _ ↦ firstBind M H V T
    apply (hit.and ((genericRow M H F).and agree)).mono
    rintro x ⟨h,p,t⟩
    have joint : Joint M (V x) L b := by
      have a := ofMaps L (w x) id (h.mono fun y q ↦ (good x y q).2)
      rwa [Ultrafilter.map_id] at a
    exact ⟨V x,lo,joint.escapesLeft k lo,firstPureOfEventually h,
      firstPureOfEventually (h.mono fun y q ↦ (good x y q).1),joint,p,
      fun _ _ ↦ rfl,fun T m ↦ t T (List.mem_toFinset.mpr m)⟩
  refine ⟨H.bind V,conditionalOfLate k r lo path ?_,retain⟩
  intro F
  apply (retain F.toList).mono
  rintro x ⟨U,t⟩
  exact ⟨L,U,lo,t.free,t.sign,t.mark,t.side,fun T m ↦
    ⟨t.oldP T (Finset.mem_toList.mpr m),rfl,t.oldV T (Finset.mem_toList.mpr m)⟩⟩

end RACatalog.S0N2.RA79.PairSamples
