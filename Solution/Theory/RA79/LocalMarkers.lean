/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LocalBefore
public import Solution.Theory.RA79.ExtremeDirections

/-! # Detecting contacts between markers and reflecting ends -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {I J A K : Vertex M} {b : ℕ}

theorem LocalCentre.markerColumn (p : LocalCentre I J A b)
    (hit : ¬ p.toCentred.Test (fun w ↦ ¬ K.val w)) :
    ∃ f, FirstColumn M A.val K.val f b ∧ ∀ z, ¬ I.val z → ¬ A.val z → f z = 7 - b := by
  classical
  unfold Centred.Test at hit
  push Not at hit
  choose x m h using hit
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f (z : X) := Extension.label M U (Germ.ofFun fun _ ↦ z) (Germ.ofFun x)
  have old (F : Finset X) : ∃ G, F ⊆ G ∧ ∀ z ∈ F, M.L z (x G) = f z := by
    have eq : ∀ᶠ G in U, ∀ z ∈ F, M.L z (x G) = f z :=
      (eventually_all_finset F).mpr fun z _ ↦ Extension.labels M U _ _
    exact (((eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)).and eq).exists
  refine ⟨f,fun F ↦ ?_,fun z iz az ↦ ?_⟩
  · obtain ⟨G,u,t⟩ := old F
    obtain ⟨H,v,r⟩ := old {x G}
    exact ⟨x G,fun i ↦ (m G).out (u i),h G,fun z i ↦ (m G).exactOn z (u i),
      (r _ (by simp)).symm.trans ((m H).up _ (v (by simp)) (m G).leaf (m G).self),t⟩
  obtain ⟨G,u,t⟩ := old {z}
  exact (t z (by simp)).symm.trans (flip M p.blue ((m G).down z (u (by simp)) iz az))

theorem LocalCentre.markerContact (p : LocalCentre I J A b)
    (nr : ¬ ManyRootExtension M) (k : Blue b)
    (e : K.EndAt b) (back : ReflectsAt M K.val b)
    (hit : ¬ p.toCentred.Test (fun w ↦ ¬ K.val w)) :
    Forces M A.val K.val ∧ EndForces M K.val A.val b := by
  classical
  obtain ⟨f,a,down⟩ := p.markerColumn hit
  have x : From M A.val K.val := by
    intro F
    obtain ⟨w,o,v,t,_⟩ := a F
    exact ⟨w,o,v,t⟩
  suffices h : EndForces M K.val A.val b from ⟨back (h.sample e),h⟩
  apply endForcesOfNoMiss
  intro y
  have dis : ¬ SharedOften A.val K.val := fun h ↦ nr (x.manyShared y.fromSupport h)
  have no : ¬ EndFrom M K.val I.val b := by
    intro ki
    exact dis ((p.inner.sample p.left).fromSupport.meetTest (back ki)).often
  have earlier : EarlierExtreme M K.val b := by
    apply a.rotateOften k _ dis
    obtain ⟨E,u⟩ := not_forall.mp no
    intro F
    obtain ⟨z,o,az,t,v⟩ := y (F ∪ E)
    have iz : ¬ I.val z := fun i ↦ u ⟨z,fun m ↦ o (by simp [m]),i,
      fun w m ↦ t w (by simp [m]),fun w m ↦ v w (by simp [m])⟩
    exact ⟨z,fun m ↦ o (by simp [m]),⟨az,down z iz az⟩,
      fun w m ↦ t w (by simp [m]),fun w m ↦ v w (by simp [m])⟩
  obtain ⟨_,u,v⟩ := earlier
  obtain ⟨_,_,⟨n,m⟩,_⟩ := v.meetTest (back u) ∅
  exact n m

end RACatalog.S0N2.RA79.PageCover.Vertex
