/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ActiveRectangles
public import Solution.Theory.RA79.BlueMatching

/-!
# Finite sets of columns detecting ordinary mixed red edges

A compactness reduction from the exclusion of a jointly red pair
of silent probes. Either endpoint may detect the edge.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ}

structure Crossing (M : code.Rep X) (b : ℕ) where
  H : Ultrafilter X
  L : Ultrafilter X
  hi : AtEnd M b H
  lo : AtEnd M (7 - b) L
  hit : Red (first M H L) ∨ Red (first M L H)

def Crossing.seen (p : Crossing M b) (x y : X) :=
  (∀ᶠ t in p.L, Red (M.L x t)) ∨ (∀ᶠ t in p.H, Red (M.L y t))

theorem mixedCover (k : Blue b)
    (ex : ∀ H L, AtEnd M b H → AtEnd M (7 - b) L → JointRed M H L →
      Silent M b H → Silent M (7 - b) L → False) :
    ∃ (F : Finset X) (S : Finset (Crossing M b)),
      ∀ x y, Extreme M F b x → Extreme M F (7 - b) y → Red (M.L x y) →
        ∃ p ∈ S, p.seen x y := by
  classical
  by_contra! bad
  let J := Finset X × Finset (Crossing M b)
  choose x y hi lo red miss using fun j : J ↦ bad j.1 j.2
  let V := Ultrafilter.of (atTop : Filter J)
  have big (j : J) : ∀ᶠ l in V, j ≤ l :=
    (eventually_ge_atTop j).filter_mono (Ultrafilter.of_le _)
  have h : AtEnd M b (V.map x) :=
    fun F ↦ (big (F,∅)).mono fun j m p a ↦ hi j p (m.1 a)
  have l : AtEnd M (7 - b) (V.map y) :=
    fun F ↦ (big (F,∅)).mono fun j m p a ↦ lo j p (m.1 a)
  have signs : ∀ᶠ j in V, ∃ d : Fin 5, Red d.val ∧ M.L (x j) (y j) = d.val :=
    Eventually.of_forall fun j ↦ ⟨⟨_,M.lt _ _⟩,red j,rfl⟩
  obtain ⟨d,f⟩ := Ultrafilter.eventually_exists_iff.mp signs
  obtain ⟨_,r,_⟩ := f.exists
  refine ex _ _ h l ⟨_,r,ofMaps V x y (f.mono fun _ t ↦ t.2)⟩ ?_ ?_
  · intro L a u
    let p : Crossing M b := ⟨_,_,h,a,.inl u⟩
    obtain ⟨j,m,t⟩ := ((big (∅,{p})).and (pull (read M (V.map x) L))).exists
    exact miss j p (m.2 (by simp)) (.inl (t.mono fun _ e ↦ e.symm ▸ u))
  intro H a u
  rw [show 7 - (7 - b) = b by rcases k with rfl|rfl <;> decide] at a
  let p : Crossing M b := ⟨_,_,a,l,.inr u⟩
  obtain ⟨j,m,t⟩ := ((big (∅,{p})).and (pull (read M (V.map y) H))).exists
  exact miss j p (m.2 (by simp)) (.inr (t.mono fun _ e ↦ e.symm ▸ u))

end RACatalog.S0N2.RA79.PairSamples
