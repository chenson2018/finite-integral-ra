/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Cones

/-!
# Disjoint finite total dominating sets in 79₈₃

Every pair of vertices is joined by a forward blue walk of length at
most eight, avoiding a prescribed finite set internally. Enlarge a finite
test against covers by two red neighbourhoods by adding these walks.
A vertex without a red contact in the enlargement would have to see
the entire test in a single blue direction.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X)

/-- A forward blue walk of four steps with internal vertices outside E. -/
def FourSteps (E : Finset X) (x y : X) :=
  ∃ h ∉ E, ∃ w ∉ E, ∃ l ∉ E,
    M.L x h = 3 ∧ M.L h w = 3 ∧ M.L w l = 3 ∧ M.L l y = 3

private theorem freshExtreme {E : Finset X} {b : ℕ} {x : X} (s : Extreme M E b x)
    (pos : 0 < b) : x ∉ E := by
  intro e
  have t := s x e
  rw [M.L_self] at t
  unfold Red at t
  omega

/-- For a red pair, use a high point matching the sign of x at y,
then a low point matching the sign of y at the high point. -/
theorem fourSteps (E : Finset X) {x y : X} (r : Red (M.L x y)) : FourSteps M E x y := by
  classical
  have ry := reverseRed M r
  obtain ⟨h,yh,hi⟩ := extreme M ry (.inl rfl) y (insert x E)
  have xh := (hi x (by simp)).resolve_left (comparable M ry rfl yh)
  have rh := reverseRed M (x := y) (y := h) (yh.symm ▸ ry)
  obtain ⟨l,hl,lo⟩ := extreme M rh (.inr rfl) h (insert y E)
  have yl := (lo y (by simp)).resolve_left (comparable M rh rfl hl)
  obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) (x := h) (y := l) (hl.symm ▸ rh)
  have out : w ∉ E := by
    intro e
    have z := hi w (Finset.mem_insert_of_mem e)
    rw [flip M (.inl rfl) hw] at z
    unfold Red at z
    omega
  exact ⟨h,fun e ↦ freshExtreme M hi (by decide) (Finset.mem_insert_of_mem e),w,out,
    l,fun e ↦ freshExtreme M lo (by decide) (Finset.mem_insert_of_mem e),xh,hw,wl,
    flip M (.inr rfl) yl⟩

/-- Concatenate a walk of four steps and one of either one or four steps.
The endpoints may be in E. -/
theorem bypass (E : Finset X) (x y : X) :
    ∃ z ∉ E, FourSteps M E x z ∧ (M.L z y = 3 ∨ FourSteps M E z y) := by
  classical
  obtain ⟨z,xz,lo⟩ := extreme M (.inl rfl) (.inr rfl) x (insert y E)
  exact ⟨z,fun e ↦ freshExtreme M lo (by decide) (Finset.mem_insert_of_mem e),
    fourSteps M E (.inl xz),((lo y (by simp)).imp (fun r ↦ fourSteps M E (reverseRed M r))
      (flip M (.inr rfl))).symm⟩

-- If an external vertex has no red contact with the walk, any blue
-- comparison from that vertex propagates in the forward direction.
private def Carries (F : Finset X) (x y : X) :=
  ∀ v, (∀ t ∈ F, ¬ Red (M.L v t)) → M.L v x = 3 → M.L v y = 3

private theorem carryFour {E : Finset X} {x y : X} (p : FourSteps M E x y) (oy : y ∉ E) :
    ∃ F : Finset X, Disjoint F E ∧ Carries M F x y := by
  classical
  obtain ⟨h,oh,w,ow,l,ol,xh,hw,wl,ly⟩ := p
  refine ⟨{h,w,l,y},by simp [oh,ow,ol,oy],fun v nr vx ↦ ?_⟩
  have vh := step M (.inl rfl) vx xh (nr h (by simp))
  have vw := step M (.inl rfl) vh hw (nr w (by simp))
  have vl := step M (.inl rfl) vw wl (nr l (by simp))
  exact step M (.inl rfl) vl ly (nr y (by simp))

private theorem carry (E : Finset X) (x y : X) (oy : y ∉ E) :
    ∃ F : Finset X, Disjoint F E ∧ Carries M F x y := by
  classical
  obtain ⟨z,oz,p,q⟩ := bypass M E x y
  obtain ⟨A,oa,f⟩ := carryFour M p oz
  have second : ∃ B : Finset X, Disjoint B E ∧ Carries M B z y := by
    rcases q with zy | q
    · exact ⟨{y},by simp [oy],fun v nr vz ↦ step M (.inl rfl) vz zy (nr y (by simp))⟩
    · exact carryFour M q oy
  obtain ⟨B,ob,g⟩ := second
  exact ⟨A ∪ B,Finset.disjoint_union_left.mpr ⟨oa,ob⟩,fun v nr vx ↦
    g v (fun t e ↦ nr t (Finset.mem_union_right _ e))
      (f v (fun t e ↦ nr t (Finset.mem_union_left _ e)) vx)⟩

/-- Every point, including each member of F, has a red neighbour in F. -/
def Dominates (F : Finset X) := ∀ v, ∃ y ∈ F, Red (M.L v y)

/-- The finite total dominating set can avoid any prescribed finite set. -/
theorem dominatingAway [Nonempty X] (E : Finset X) :
    ∃ G : Finset X, Disjoint G E ∧ Dominates M G := by
  classical
  obtain ⟨F,of',test⟩ := uncoveredAway M E
  have pick (x y : X) : ∃ D : Finset X, Disjoint D E ∧ (y ∈ F → Carries M D x y) := by
    by_cases e : y ∈ F
    · obtain ⟨D,o,c⟩ := carry M E x y (Finset.disjoint_left.mp of' e)
      exact ⟨D,o,fun _ ↦ c⟩
    · exact ⟨∅,by simp,fun p ↦ (e p).elim⟩
  choose D out rule using pick
  let G := F ∪ F.biUnion fun x ↦ F.biUnion (D x)
  refine ⟨G,Finset.disjoint_union_left.mpr ⟨of',Finset.disjoint_left.mpr ?_⟩,fun v ↦ ?_⟩
  · intro t mt
    obtain ⟨x,_,p⟩ := Finset.mem_biUnion.mp mt
    obtain ⟨y,_,q⟩ := Finset.mem_biUnion.mp p
    exact Finset.disjoint_left.mp (out x y) q
  by_contra! no
  have both {b : ℕ} (blue : b = 3 ∨ b = 4) : ∃ t ∈ F, v ≠ t ∧ M.L v t ≠ b := by
    obtain ⟨h,w,vh,_,_,_,cov⟩ := coverAbove M blue v (.inl rfl) F
    obtain ⟨t,ft,nh,nw⟩ := test h w
    exact ⟨t,ft,fun e ↦ nh (.inl (e ▸ vh)),fun a ↦ (cov t ft a).elim nh nw⟩
  obtain ⟨x,fx,nx,back⟩ := both (.inr rfl)
  obtain ⟨y,fy,_,ny⟩ := both (.inl rfl)
  have vx : M.L v x = 3 := by
    have lt : M.L v x < 5 := M.lt _ _
    have nz := mt (M.eq_zero_iff _ _).mp nx
    have nr := no x (Finset.mem_union_left _ fx)
    unfold Red at nr
    omega
  exact ny (rule x y fy v (fun t e ↦ no t (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨x,fx,Finset.mem_biUnion.mpr ⟨y,fy,e⟩⟩))) vx)

theorem disjointDominating [Nonempty X] :
    ∃ f : ℕ → Finset X, (∀ n, Dominates M (f n)) ∧ Pairwise (fun i j ↦ Disjoint (f i) (f j)) := by
  classical
  have more (F : Finset (Finset X)) (_ : ∀ p ∈ F, Dominates M p) :
      ∃ q, Dominates M q ∧ ∀ p ∈ F, Disjoint p q := by
    obtain ⟨q,o,h⟩ := dominatingAway M (F.biUnion id)
    exact ⟨q,h,fun p fp ↦ Finset.disjoint_left.mpr fun t tp ↦
      Finset.disjoint_left.mp o.symm (Finset.mem_biUnion.mpr ⟨p,fp,tp⟩)⟩
  exact exists_seq_of_forall_finset_exists' (Dominates M) Disjoint more

theorem catalogDominating {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    ∃ f : ℕ → Finset X, (∀ n x, ∃ y ∈ f n, Red (R.L x y)) ∧
      Pairwise (fun i j ↦ Disjoint (f i) (f j)) := by
  have : Nonempty X := ⟨root⟩
  exact disjointDominating _

end RACatalog.S0N2.RA79
