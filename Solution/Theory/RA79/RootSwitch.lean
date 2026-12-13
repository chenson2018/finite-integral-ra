/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IntervalEdge

/-! # Switching across a root with two convex contacts -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion IntervalContacts
namespace IntervalEdge

variable {X : Type*} {M : code.Rep X} {x y p q : X} {d b : ℕ}

/-- Red neighbours whose blue contacts across the root have a gap. -/
def Gaps (M : code.Rep X) (x : X) : Set X :=
  {y | ∃ d, Red d ∧ M.L x y = 3 - d ∧ ¬ ConvexAt M x d y}

theorem convexOfNotMem (r : Red d) (a : M.L x y = 3 - d) (n : y ∉ Gaps M x) :
    ConvexAt M x d y := by
  by_contra f
  exact n ⟨d,r,a,f⟩

/-- If the blue contacts of y lie above p, then any convex neighbour q
on y's side of the root lying below p must lie below y. -/
theorem switchAt (f : ConvexAt M x d y) (g : ConvexAt M x d q)
    (r : Red d) (k : Blue b) (a : M.L x y = 3 - d)
    (e : M.L x p = d) (h : Red (M.L y p)) (s : Side M x y p d b)
    (i : M.L x q = 3 - d) (qp : M.L q p = b) : M.L q y = b := by
  have n : ¬ Red (M.L q p) := fun z ↦ rb z k qp
  have ne : y ≠ q := fun t ↦ n (t ▸ h)
  obtain ⟨t,j,yt,qt⟩ := sharedBlue r a i ne
  have pt := forcedAt f r k a e h s j yt
  have qT := step M k qp pt qt
  have nr := comparable M (rr r) i a
  by_cases l : M.L t y = b
  · exact step M k qT l nr
  have ty := blueOf (oppositeOutside r a) j yt
  have yT : M.L y t = b := by
    by_contra z
    exact l ((flip M (br k) (show M.L y t = 7 - b by unfold Blue at *; omega)).trans (bd k))
  obtain ⟨u,m,yu⟩ := bracket M r (br k) (oppositeOutside r a).1
  have uy := (flip M (br k) yu).trans (bd k)
  have pu := forcedAt f r k a e h s m (fun z ↦ rb z (br k) yu)
  have ut := step M k uy yT (comparable M r m j)
  have nu : ¬ Red (M.L q u) := by
    intro z
    have alt : Side M x q u d (7 - b) :=
      ⟨p,e,flip M k pu,fun w ↦ rb w k qp⟩
    have := forcedAt g r (br k) i m z alt j qt
    unfold Blue at k
    omega
  exact step M k (step M k qp pu nu) uy nr

end IntervalEdge
end RACatalog.S0N2.RA79
