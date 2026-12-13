/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointOrders

/-! # Directed red paths between simultaneous roots -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion
variable {X I : Type*} [LinearOrder I] {M : code.Rep X} {a b c d : ℕ}

/-- A directed red path in either direction between the two endpoints. -/
def RootPath (M : code.Rep X) (p q w : X) :=
  Red (M.L p w) ∧ Red (M.L q w) ∧ M.L p w ≠ M.L q w

namespace RootPath
variable {p q w z : X}

theorem bothSigns (pq : Blue (M.L p q)) (r : Red a) :
    ∃ w, RootPath M p q w ∧ M.L p w = a ∧ M.L w q = a := by
  have ne : p ≠ q := fun e ↦ by rw [e,M.L_self] at pq; exact absurd pq (by decide)
  obtain ⟨w,pw,qw⟩ := both r (rr r) ne (fun t ↦ rb t pq rfl)
  refine ⟨w,⟨pw.symm ▸ r,qw.symm ▸ rr r,?_⟩,pw,(rev (rr r) qw).trans (rd r)⟩
  rw [pw,qw]
  unfold Red at r
  omega

/-- A red edge to another common neighbour would have to complete both
red triangles cyclically, forcing the two signs to coincide. -/
theorem clear (h : RootPath M p q w) (pz : Red (M.L p z)) (qz : Red (M.L q z)) :
    ¬ Red (M.L w z) := fun wz ↦
  h.2.2 ((cyc h.1 rfl pz wz).2.symm.trans (cyc h.2.1 rfl qz wz).2)

theorem independent (M : code.Rep X) (p q : X) : Independent M (RootPath M p q) :=
  fun _ _ h g ↦ h.clear g.1 g.2.1

theorem blue (h : RootPath M p q w) (pz : Red (M.L p z)) (qz : Red (M.L q z))
    (ne : w ≠ z) : Blue (M.L w z) := by
  have nz := mt (M.eq_zero_iff _ _).mp ne
  have nr := h.clear pz qz
  have lt : M.L w z < 5 := M.lt _ _
  unfold Red at nr
  unfold Blue
  omega

theorem blueSame (h : RootPath M p q w) (r : Red a) (pz : M.L p z = a) (qz : M.L q z = a) :
    Blue (M.L w z) :=
  h.blue (pz.symm ▸ r) (qz.symm ▸ r) fun e ↦ h.2.2 (by rw [e,pz,qz])

/-- The predecessors among path vertices form nested initial segments
along any blue chain of common neighbours. -/
theorem nested {t : X} (k : Blue b) (zt : M.L z t = b) (pt : Red (M.L p t))
    (qt : Red (M.L q t)) :
    {w | RootPath M p q w ∧ M.L w z = b} ⊆ {w | RootPath M p q w ∧ M.L w t = b} :=
  fun _ h ↦ ⟨h.1,step M k h.2 zt (h.1.clear pt qt)⟩

/-- Meeting every path in red excludes both signs at the endpoint. -/
theorem missesEndpoint (pq : Blue (M.L p q)) (hit : ∀ w, RootPath M p q w → Red (M.L w z)) :
    ¬ Red (M.L p z) := by
  intro r
  obtain ⟨w,h,e,_⟩ := bothSigns pq r
  exact comparable M r e rfl (hit w h)

end RootPath

namespace JointRoots
variable {p x y : I → X} (o : JointRoots M p x y a b c d) {i j k l : I} {w m : X}

include o

theorem pathBlue (h : RootPath M (p i) (p j) w) (k : I) :
    Blue (M.L w (x k)) ∧ Blue (M.L w (y k)) :=
  ⟨h.blueSame o.red (o.anchors i k).1 (o.anchors j k).1,
    h.blueSame (rr o.red) (rev o.red (o.anchors i k).2) (rev o.red (o.anchors j k).2)⟩

theorem blueRoots (ne : i ≠ j) : Blue (M.L (p i) (p j)) := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact .inl (o.order _ _ h)
  exact .inr (flip M (.inl rfl) (o.order _ _ h))

/-- A reverse midpoint cannot serve two different diagonal pairs. -/
theorem reverseUnique (ym : M.L (y i) m = b) (mx : M.L m (x i) = b)
    (ym' : M.L (y j) m = b) (mx' : M.L m (x j) = b) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (tri o.blue ym mx' (o.late _ _ h)).elim
  · exact h
  exact (tri o.blue ym' mx (o.late _ _ h)).elim

private theorem reverseBlueOfClear (mx : M.L m (x k) = b) (nr : ¬ Red (M.L (p i) m)) :
    Blue (M.L (p i) m) := by
  have nz : M.L (p i) m ≠ 0 := by
    intro t
    rw [← (M.eq_zero_iff _ _).mp t] at mx
    exact rb o.red o.blue ((o.anchors i k).1.symm.trans mx)
  have lt : M.L (p i) m < 5 := M.lt _ _
  unfold Red at nr
  unfold Blue
  omega

/-- Witnessing just one central path of each sign at a root suffices.
The two paths may use different second roots. -/
theorem reverseBlueOfPaths {v : X} (pw : M.L (p i) w = a) (vp : M.L v (p i) = a)
    (xw : M.L (x k) w = b) (wy : M.L w (y l) = b)
    (xv : M.L (x k) v = b) (vy : M.L v (y l) = b)
    (ym : M.L (y l) m = b) (mx : M.L m (x k) = b) : Blue (M.L (p i) m) := by
  apply o.reverseBlueOfClear mx
  intro r
  have signs : M.L (p i) m = a ∨ M.L (p i) m = 3 - a := by
    have := o.red
    unfold Red at *
    omega
  rcases signs with e|e
  · exact comparable M o.red pw e (diagonal M o.blue wy ym mx xw)
  exact comparable M (rr o.red) (rev o.red vp) e (diagonal M o.blue vy ym mx xv)

/-- If all paths between a pair of roots lie in the same blue interval,
a midpoint in the reverse interval is blue to the first root. -/
theorem reverseBlue (ne : i ≠ j)
    (sep : ∀ w, RootPath M (p i) (p j) w → M.L (x k) w = b ∧ M.L w (y l) = b)
    (ym : M.L (y l) m = b) (mx : M.L m (x k) = b) : Blue (M.L (p i) m) := by
  apply o.reverseBlueOfClear mx
  apply RootPath.missesEndpoint (o.blueRoots ne)
  intro w h
  exact diagonal M o.blue (sep w h).2 ym mx (sep w h).1

/-- Simultaneous separation gives a red rectangle between paths and reverse
midpoints, and a blue rectangle between roots and reverse midpoints. -/
theorem reverseRectangles [Nontrivial I]
    (sep : ∀ i j w, RootPath M (p i) (p j) w → M.L (x k) w = b ∧ M.L w (y l) = b)
    (ym : M.L (y l) m = b) (mx : M.L m (x k) = b) :
    (∀ i j w, RootPath M (p i) (p j) w → Red (M.L w m)) ∧
      ∀ i, Blue (M.L (p i) m) := by
  refine ⟨fun i j w h ↦ diagonal M o.blue (sep i j w h).2 ym mx (sep i j w h).1,?_⟩
  intro i
  obtain ⟨j,ne⟩ := exists_ne i
  exact o.reverseBlue ne.symm (sep i j) ym mx

end JointRoots
end RACatalog.S0N2.RA79
