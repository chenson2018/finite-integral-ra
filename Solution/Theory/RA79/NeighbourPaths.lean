/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.WallPaths
public import Solution.Theory.RA79.Cones

/-!
# Deleting the red neighbourhood of a point in 79₈₃

After deleting any subset of a red neighbourhood together with finitely
many additional vertices, the remaining points are all within seven steps
of each other. A step can be red in either direction or blue forward.
The two blue cones at the centre need not be blocks.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra Filter Deletion

variable {X : Type*} (M : code.Rep X) {b : ℕ}

/-- Points above p with only finitely many red contacts below p.
For b = 4 the order is reversed. -/
def SparseAcross (p : X) (b : ℕ) (x : X) :=
  M.L p x = b ∧ Set.Finite {v | M.L v p = b ∧ Red (M.L x v)}

/-- A sufficiently high red neighbour h of p is also red to x.
Otherwise a blue path h < v < p gives a new red contact below p. -/
theorem SparseAcross.hit {p x : X} (k : Blue b) (s : SparseAcross M p b x) :
    ∃ F : Finset X, ∀ h, Red (M.L p h) → Extreme M F b h → Red (M.L x h) := by
  classical
  refine ⟨insert x s.2.toFinset,fun h ph hi ↦ ?_⟩
  by_contra n
  have xh := (hi x (by simp)).resolve_left n
  obtain ⟨v,hv,vp⟩ := middle M k (reverseRed M ph)
  have xv := diagonal M k xh hv vp s.1
  have bad := hi v (Finset.mem_insert_of_mem (s.2.mem_toFinset.mpr ⟨vp,xv⟩))
  rw [flip M k hv] at bad
  unfold Red Blue at *
  omega

theorem sparseAcrossBlock (p : X) (k : Blue b) : Block M (SparseAcross M p b) := by
  classical
  choose h ph hi using extreme M (.inl rfl) k p
  apply limitBlock M (f := atTop) h
  intro x s
  obtain ⟨F,t⟩ := SparseAcross.hit M k s
  exact (eventually_ge_atTop F).mono fun G sub ↦
    t (h G) (.inl (ph G)) (fun y m ↦ hi G y (sub m))

/-- Points in either cone occur arbitrarily high relative
to any finite test, allowing red exceptions in this comparison. -/
theorem freshCone (p : X) (k : Blue b) (F : Finset X) :
    ∃ h ∉ F, M.L p h = b ∧ Extreme M F b h := by
  classical
  obtain ⟨q,pq,_⟩ := M.wit p p 1 2 (by decide) (by decide)
    (by rw [M.L_self]; decide)
  obtain ⟨h,qh,hi⟩ := extreme M (reverseRed M (.inl pq)) k q (insert p F)
  have top : Extreme M F b h := fun x m ↦ hi x (Finset.mem_insert_of_mem m)
  have out : h ∉ F := by
    intro m
    have := top _ m
    rw [M.L_self] at this
    unfold Red Blue at *
    omega
  exact ⟨h,out,(hi p (by simp)).resolve_left
    (comparable M (reverseRed M (.inl pq)) rfl qh),top⟩

/-- From a high point, at most two red steps reach the opposite cone.
All three vertices can avoid a prescribed finite set and the entire
red neighbourhood of p. -/
theorem coneBridge (p : X) (k : Blue b) (F : Finset X) :
    ∃ h z, h ∉ F ∧ M.L p h = b ∧ Extreme M F b h ∧ z ∉ F ∧ M.L z p = b ∧
      (Red (M.L h z) ∨ ∃ t ∉ F, M.L p t = b ∧ Red (M.L h t) ∧ Red (M.L t z)) := by
  classical
  let G := insert p F
  let bad (x) := ∃ d, Red d ∧ ∀ y, M.L x y = d → y ∈ G ∨ Red (M.L y p)
  have fin := finiteSide M (A := bad) G (fun _ h ↦ h) (neighbourhood M p)
  obtain ⟨h,o,ph,hi⟩ := freshCone M p k (F ∪ fin.toFinset)
  have ok : ¬ bad h := fun s ↦ o (Finset.mem_union_right _ (fin.mem_toFinset.mpr s))
  refine ⟨h,?_⟩
  have fresh : h ∉ F := fun m ↦ o (Finset.mem_union_left _ m)
  have hi' : Extreme M F b h := fun x m ↦ hi x (Finset.mem_union_left _ m)
  have many {t : X} (pt : M.L p t = b) (n : ¬ SparseAcross M p b t) :
      ∃ z ∉ F, M.L z p = b ∧ Red (M.L t z) := by
    by_contra! no
    exact n ⟨pt,F.finite_toSet.subset fun z m ↦ by_contra fun o ↦ no z o m.1 m.2⟩
  by_cases s : SparseAcross M p b h
  · obtain ⟨d,r,miss⟩ := sparseAcrossBlock M p k h s
    unfold bad at ok
    push Not at ok
    obtain ⟨t,ht,out,n⟩ := ok d r
    have tf : t ∉ F := fun m ↦ out (Finset.mem_insert_of_mem m)
    have ne : M.L t p ≠ 0 := fun e ↦ out (Finset.mem_insert.mpr (.inl ((M.eq_zero_iff _ _).mp e)))
    have lt : M.L t p < 5 := M.lt _ _
    have rt : Red (M.L h t) := ht.symm ▸ r
    by_cases e : M.L t p = b
    · exact ⟨t,fresh,ph,hi',tf,e,.inl rt⟩
    have pt : M.L p t = b := by
      have blue : M.L t p = 3 ∨ M.L t p = 4 := by unfold Red at n; omega
      rw [flip M blue rfl]; unfold Blue at k; omega
    obtain ⟨z,oz,zp,tz⟩ := many pt (fun st ↦ miss _ st ht)
    exact ⟨z,fresh,ph,hi',oz,zp,.inr ⟨t,tf,pt,rt,tz⟩⟩
  obtain ⟨z,oz,zp,hz⟩ := many ph s
  exact ⟨z,fresh,ph,hi',oz,zp,.inl hz⟩

private theorem reachCone {A : X → Prop} (p : X) (k : Blue b)
    (small : Set.Finite {x | A x ∧ ¬ Red (M.L x p)})
    {x} (ox : ¬ A x) :
    ∃ z, ¬ A z ∧ M.L z p = b ∧ ∃ n ≤ 3, OutsideWalk M A b x n z := by
  classical
  let F := insert x small.toFinset
  obtain ⟨h,z,hf,ph,hi,zf,zp,route⟩ := coneBridge M p k F
  have out {u} (m : u ∉ F) (r : ¬ Red (M.L u p)) : ¬ A u :=
    fun a ↦ m (Finset.mem_insert_of_mem (small.mem_toFinset.mpr ⟨a,r⟩))
  have out' {u} (m : u ∉ F) (e : M.L p u = b) : ¬ A u :=
    out m (fun r ↦ rb (reverseRed M r) k e)
  have oh := out' hf ph
  have oz := out zf (fun r ↦ rb r k zp)
  have w : OutsideWalk M A b x 1 h := .snoc .nil ox oh (hi x (by simp [F]))
  refine ⟨z,oz,zp,?_⟩
  rcases route with r | ⟨t,m,pt,ht,tz⟩
  · exact ⟨2,by decide,.snoc w oh oz (.inl r)⟩
  have ot := out' m pt
  exact ⟨3,by decide,.snoc (.snoc w oh ot (.inl ht)) ot oz (.inl tz)⟩

theorem OutsideWalk.append {A : X → Prop} {x y z : X} {n l : ℕ}
    (first : OutsideWalk M A b x n y) (last : OutsideWalk M A b y l z) :
    OutsideWalk M A b x (n+l) z := by
  induction last with
  | nil => exact first
  | snoc _ u v e ih => exact .snoc ih u v e

/-- A deletion that lies in one red neighbourhood up to a finite set
cannot separate any two remaining points. The centre itself can be deleted. -/
theorem neighbourhoodBound {A : X → Prop} (p : X)
    (small : Set.Finite {x | A x ∧ ¬ Red (M.L x p)})
    {x y} (ox : ¬ A x) (oy : ¬ A y) :
    ∃ n ≤ 7, OutsideWalk M A 3 x n y := by
  obtain ⟨u,ou,up,n,bn,left⟩ := reachCone M p (.inl rfl) small ox
  obtain ⟨v,ov,vp,m,bm,right⟩ := reachCone M p (.inr rfl) small oy
  have uv := or_iff_not_imp_left.mpr (step M (.inl rfl) up (flip M (.inr rfl) vp))
  exact ⟨n+1+m,by omega,OutsideWalk.append M (.snoc left ou ov uv) right.back⟩

/-- If deleting A separates x from y, infinitely many members of A
escape the red neighbourhood of every prescribed point. -/
theorem neighbourhoodObstruction {A : X → Prop} {x y : X} (ox : ¬ A x) (oy : ¬ A y)
    (fail : ¬ OutsidePath M A 3 x y) (p : X) :
    Set.Infinite {t | A t ∧ ¬ Red (M.L t p)} := by
  intro fin
  obtain ⟨_,_,w⟩ := neighbourhoodBound M p fin ox oy
  exact fail w.path

end RACatalog.S0N2.RA79
