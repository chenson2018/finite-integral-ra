/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.NoOpposed
public import Solution.Theory.RA79.EndSetup

/-! # Signed profiles at the low end -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {P : X → ℕ} {d : ℕ}

/-- Record the outgoing red label at each test point, using zero elsewhere. -/
def SignedLow (M : code.Rep X) (P : X → ℕ) :=
  ∀ F : Finset X, ∃ x ∉ F, ∀ u ∈ F,
    (∀ d, Red d → (P u = d ↔ M.L x u = d)) ∧
    (Red (M.L u x) ∨ M.L u x = 4) ∧ P u ≤ 2

theorem matchRed {x u : X} {n : ℕ}
    (e : ∀ d, Red d → (n = d ↔ M.L x u = d)) : Red n ↔ Red (M.L u x) := by
  refine ⟨fun r ↦ reverseRed M (((e n r).mp rfl).symm ▸ r),fun r ↦ ?_⟩
  have s := reverseRed M r
  exact ((e _ s).mpr rfl).symm ▸ s

theorem SignedLow.endAt (s : SignedLow M P) : EndLimit M (fun u ↦ Red (P u)) 4 := by
  intro F
  obtain ⟨x,o,t⟩ := s F
  exact ⟨x,o,fun u m ↦ ⟨matchRed (t u m).1,(t u m).2.1⟩⟩

theorem signedHit (M : code.Rep X) (a : X) (r : Red d) :
    ∃ P, SignedLow M P ∧ P a = d := by
  classical
  choose z hit side using extreme M (rr r) (show 4 = 3 ∨ 4 = 4 from .inr rfl) a
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let l (u : X) (F : Finset X) : Fin 5 := ⟨M.L (z F) u,M.lt _ _⟩
  have pick (u) : ∃ c : Fin 5, ∀ᶠ F in (U : Filter _), l u F = c :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun F ↦ ⟨l u F,rfl⟩)
  choose c eq using pick
  let P (u) := if (c u).val ≤ 2 then (c u).val else 0
  refine ⟨P,fun F ↦ ?_,?_⟩
  · have sub : ∀ᶠ G in (U : Filter (Finset X)), F ⊆ G :=
      (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
    have all : ∀ᶠ G in (U : Filter _), ∀ u ∈ F, l u G = c u :=
      (eventually_all_finset F).mpr fun u _ ↦ eq u
    obtain ⟨G,h,e⟩ := (sub.and all).exists
    refine ⟨z G,fun m ↦ ?_,fun u m ↦ ⟨?_,side G _ (h m),?_⟩⟩
    · have := side G _ (h m)
      rw [M.L_self] at this
      unfold Red at this
      omega
    · intro t rt
      have i : M.L (z G) u = (c u).val := congrArg Fin.val (e u m)
      rw [i]
      unfold P Red at *
      split <;> omega
    unfold P
    split <;> omega
  obtain ⟨G,g⟩ := (eq a).exists
  have i : (c a).val = d := (congrArg Fin.val g.symm).trans ((rev (rr r) (hit G)).trans (rd r))
  unfold P
  rw [i,ite_eq_left (by unfold Red at r; omega)]

private theorem signedFrom (small : Set.Finite {P | SignedLow M P}) (A : Vertex M)
    (r : Red d) : ∃ P, SignedLow M P ∧ From M A.val (fun a ↦ P a = d) := by
  classical
  let := small.fintype
  by_contra! bad
  choose F fail using fun p : {P | SignedLow M P} ↦ not_forall.mp (bad p.val p.property)
  obtain ⟨a,o,t⟩ := A.property (Finset.univ.biUnion F)
  obtain ⟨P,s,h⟩ := signedHit M a r
  let p : {P | SignedLow M P} := ⟨P,s⟩
  have sub : F p ⊆ Finset.univ.biUnion F := fun _ m ↦
    Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,m⟩
  exact fail p ⟨a,fun m ↦ o (sub m),h,fun u m ↦ t u (sub m)⟩

theorem SignedLow.avoid (free : ∀ x y c e, ¬ HalfGraph M x y c e) (fin : StraightEnds M)
    (s : SignedLow M P) (A : Vertex M) {d : ℕ} (r : Red d)
    (f : From M A.val (fun a ↦ P a = d)) :
    ∃ Q : Vertex M, Q.EndAt 4 ∧ Q.Adj A ∧
      ¬ Forces M Q.val (fun x ↦ A.val x ∧ ∃ t, A.val t ∧ M.L x t = d) := by
  classical
  let Q : Vertex M := ⟨_,s.endAt.limit⟩
  have adj : A.Adj Q := by
    intro F
    obtain ⟨x,o,k,t⟩ := f F
    exact ⟨x,o,show Red (P x) from k.symm ▸ r,t⟩
  refine ⟨Q,s.endAt,adj.symm free,?_⟩
  rintro ⟨G,g⟩
  apply noSteps fin r (fun x ↦ A.val x ∧ ∃ t, A.val t ∧ M.L x t = d) (fun a ↦ P a = d)
  · intro F S h
    obtain ⟨x,o,t⟩ := s (F ∪ S ∪ G)
    refine ⟨x,fun m ↦ o (by simp [m]),g x (fun m ↦ o (by simp [m]))
      (fun y m ↦ matchRed (t y (by simp [m])).1),fun y m ↦ ?_⟩
    exact rev r ((t y (by simp [m])).1 d r |>.mp (h y m))
  intro F S h
  choose p w using fun y : ↥S ↦ (h y y.property).2
  obtain ⟨x,o,k,t⟩ := f (F ∪ S ∪ Finset.univ.image p)
  refine ⟨x,fun m ↦ o (by simp [m]),k,fun y m ↦ ?_⟩
  let i : ↥S := ⟨y,m⟩
  have u := (t y (by simp [m])).mp (h y m).1
  have v := (t (p i) (Finset.mem_union_right _
    (Finset.mem_image_of_mem p (Finset.mem_univ i)))).mp (w i).1
  exact (cyc r (w i).2 u v).1

theorem signedAvoid (free : ∀ x y c e, ¬ HalfGraph M x y c e) (fin : StraightEnds M)
    (small : Set.Finite {P | SignedLow M P}) (A : Vertex M) {d : ℕ} (r : Red d) :
    ∃ Q : Vertex M, Q.EndAt 4 ∧ Q.Adj A ∧
      ¬ Forces M Q.val (fun x ↦ A.val x ∧ ∃ t, A.val t ∧ M.L x t = d) := by
  classical
  obtain ⟨P,s,f⟩ := signedFrom small A r
  exact s.avoid free fin A r f

end RACatalog.S0N2.RA79.PageCover.Vertex
