/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ActiveRectangles

/-!
# Covering one end by ordered hits

Exclude a silent probe at each end. A single finite list of
opposite columns then detects an ordinary region on one end.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ}

def EndCover (M : code.Rep X) (b : ℕ) :=
  ∃ (F : Finset X) (S : Finset (Ultrafilter X)), (∀ L ∈ S, AtEnd M (7 - b) L) ∧
    ∀ x, Extreme M F b x → ∃ L ∈ S, ∀ᶠ y in L, Red (M.L x y)

theorem endCover_iff : EndCover M b ↔ ¬ ∃ H, AtEnd M b H ∧ Silent M b H := by
  classical
  constructor
  · rintro ⟨F,S,lo,cov⟩ ⟨H,h,s⟩
    have seen : ∀ᶠ x in H, HasTarget M (fun i : ↥S ↦ i.val) x := by
      apply (h F).mono
      intro x m
      obtain ⟨L,a,c⟩ := cov x m
      exact ⟨⟨L,a⟩,c⟩
    obtain ⟨i,r⟩ := (targetTest H (fun i : ↥S ↦ i.val)).mp seen
    exact s _ (lo _ i.property) r
  intro no
  by_contra neg
  unfold EndCover at neg
  push Not at neg
  let I := {L // AtEnd M (7 - b) L}
  let J := Finset X × Finset I
  have trial (j : J) : ∃ x, Extreme M j.1 b x ∧
      ∀ i ∈ j.2, ¬ ∀ᶠ y in i.val, Red (M.L x y) := by
    obtain ⟨x,h,v⟩ := neg j.1 (j.2.image Subtype.val) (by
      intro L l
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp l
      exact i.property)
    exact ⟨x,h,fun i m ↦ Ultrafilter.eventually_not.mp (v i.val (Finset.mem_image_of_mem _ m))⟩
  choose x far miss using trial
  let V := Ultrafilter.of (atTop : Filter J)
  have big (j : J) : ∀ᶠ l in V, j ≤ l :=
    (eventually_ge_atTop j).filter_mono (Ultrafilter.of_le _)
  refine no ⟨V.map x, fun F ↦ (big (F,∅)).mono fun j m p a ↦ far j p (m.1 a),?_⟩
  intro L l r
  let i : I := ⟨L,l⟩
  obtain ⟨j,m,t⟩ := ((big (∅,{i})).and (pull (read M (V.map x) L))).exists
  exact miss j i (m.2 (by simp)) (t.mono fun _ e ↦ e.symm ▸ r)

theorem oneEndCover
    (ex : ∀ H L, AtEnd M b H → AtEnd M (7 - b) L →
      Silent M b H → Silent M (7 - b) L → False) :
    EndCover M b ∨ EndCover M (7 - b) := by
  by_cases d : ∃ H, AtEnd M b H ∧ Silent M b H
  · obtain ⟨H,h,s⟩ := d
    exact .inr (endCover_iff.mpr fun ⟨L,l,t⟩ ↦ ex _ _ h l s t)
  exact .inl (endCover_iff.mpr d)

end RACatalog.S0N2.RA79.PairSamples
