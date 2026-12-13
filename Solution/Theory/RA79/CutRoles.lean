/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.DeletionSplit

/-!
# Both roles recur at both ends of a cut in 79₈₃

Any block separating two nonempty pieces must have red edges arbitrarily
far from a finite sample, even among the points below the lower piece.
This forces both roles to occur arbitrarily high and arbitrarily low.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Deletion.Split

variable {X : Type*} {M : code.Rep X} {b d : ℕ} {x y : X} {S : Split M b}

/-- A point in the deleted block below some member of C. -/
def Lower (S : Split M b) (x : X) := S.A x ∧ ∃ c, S.C c ∧ M.L x c = b

/-- A point in the deleted block above some member of D. -/
def Upper (S : Split M b) (x : X) := S.A x ∧ ∃ z, S.D z ∧ M.L z x = b

theorem Lower.swap (l : S.Lower x) : S.swap.Upper x := by
  obtain ⟨a,c,o,p⟩ := l
  exact ⟨a,c,o,flip M S.k p⟩

theorem Upper.swap (h : S.Upper x) : S.swap.Lower x := by
  obtain ⟨a,c,o,p⟩ := h
  exact ⟨a,c,o,flip M S.k p⟩

theorem high (o : S.C x) (r : Red d) (F : Finset X) :
    ∃ h, S.Upper h ∧ M.L x h = d ∧ ∀ z ∈ F, Red (M.L z h) ∨ M.L z h = b := by
  obtain ⟨h,u,a,m,t,e,g⟩ := low (S := S.swap) o r F
  rw [bd S.k] at g
  exact ⟨h,⟨a,u,m,(flip M (br S.k) t).trans (bd S.k)⟩,e,g⟩

/-- At a red edge of the block each endpoint has only one possible role. -/
theorem edgeRoles (u : S.A x) (v : S.A y) (r : Red (M.L x y)) :
    S.Role x (3 - M.L x y) ∧ S.Role y (M.L x y) := by
  obtain ⟨d,k,m⟩ := S.block x u
  obtain ⟨a,t,n⟩ := S.block y v
  have p := m y v
  have q := n x u
  rw [rev r rfl] at q
  have e : d = 3 - M.L x y := by unfold Red at *; omega
  have f : a = M.L x y := by unfold Red at *; omega
  exact ⟨⟨u,rr r,e ▸ m⟩,⟨v,r,f ▸ n⟩⟩

/-- Take a high h and a point v in D red to h. A low t with the
same sign at v is below h. The return from h supplies its neighbour w. -/
theorem lowerEdge (S : Split M b) (F : Finset X) :
    ∃ t w, S.Lower t ∧ S.Lower w ∧ t ∉ F ∧ w ∉ F ∧ Red (M.L t w) := by
  classical
  obtain ⟨c,u⟩ := S.lo
  obtain ⟨h,⟨a,x,o,xh⟩,_,hi⟩ := high (S := S) u (.inl rfl) F
  obtain ⟨d,rd,miss⟩ := S.block h a
  have role : S.Role h d := ⟨a,rd,miss⟩
  have ne : h ≠ x := fun e ↦ S.right o (e ▸ a)
  obtain ⟨v,hv,xv⟩ := both rd (.inl rfl) ne (fun r ↦ rb (reverseRed M r) S.k xh)
  have dv := ((S.cover v).resolve_left (role.miss hv)).resolve_left
    (fun cv ↦ rb (reverseRed M (.inl xv)) S.k (S.cross cv o))
  have rv : Red (M.L v h) := reverseRed M (hv.symm ▸ rd)
  obtain ⟨t,z,at',cz,tz,vt,lo⟩ := low (S := S) dv rv (insert h F)
  have th := (flip M (br S.k) ((lo h (by simp)).resolve_left
    (comparable M rv rfl vt))).trans (bd S.k)
  obtain ⟨w,l,aw,cl,hw,wl,tw,_⟩ :=
    bridgeReturn o role xh (fun _ du e ↦ tri S.k e tz (S.cross cz du)) th
  refine ⟨t,w,⟨at',z,cz,tz⟩,⟨aw,l,cl,wl⟩,?_,?_,tw⟩
  · intro m
    have e := lo t (Finset.mem_insert_of_mem m)
    rw [M.L_self] at e
    have k := S.k
    unfold Red Blue at *
    omega
  intro m
  have e := hi w m
  rw [flip M S.k hw] at e
  have k := S.k
  unfold Red Blue at *
  omega

theorem lowerRole (S : Split M b) (r : Red d) : ∃ x, S.Lower x ∧ S.Role x d := by
  obtain ⟨t,w,u,v,_,_,e⟩ := S.lowerEdge ∅
  obtain ⟨m,n⟩ := edgeRoles u.1 v.1 e
  by_cases eq : M.L t w = d
  · exact ⟨w,v,eq ▸ n⟩
  have : 3 - M.L t w = d := by unfold Red at *; omega
  exact ⟨t,u,this ▸ m⟩

theorem highRole (S : Split M b) (r : Red d) (F : Finset X) :
    ∃ h, S.Upper h ∧ S.Role h d ∧ ∀ z ∈ F, Red (M.L z h) ∨ M.L z h = b := by
  obtain ⟨t,⟨_,c,u,p⟩,e⟩ := S.lowerRole (rr r)
  obtain ⟨h,x,v,w,l,_,m⟩ := recurrent (S := S.swap) u
    (show S.swap.Role t (3-d) from e) (flip M S.k p) F
  rw [rd r] at v
  rw [bd S.k] at m
  exact ⟨h,⟨v.1,x,w,(flip M (br S.k) l).trans (bd S.k)⟩,v,m⟩

theorem lowRole (S : Split M b) (r : Red d) (F : Finset X) :
    ∃ t, S.Lower t ∧ S.Role t d ∧ ∀ z ∈ F, Red (M.L z t) ∨ M.L z t = 7-b := by
  obtain ⟨t,⟨a,c,u,p⟩,v,m⟩ := S.swap.highRole r F
  exact ⟨t,⟨a,c,u,(flip M (br S.k) p).trans (bd S.k)⟩,v,m⟩

/-- A point of A with no predecessor in D has infinitely many red
neighbours among the lower points of A, even above a high point. -/
theorem lowerNeighbours (u : S.A x) (n : ¬ S.Upper x) :
    Set.Infinite {t | S.Lower t ∧ Red (M.L x t)} := by
  classical
  intro fin
  obtain ⟨d,r,m⟩ := S.block x u
  obtain ⟨h,⟨_,z,v,zh⟩,p,top⟩ := S.highRole r (insert x fin.toFinset)
  have q : S.Role x d := ⟨u,r,m⟩
  have xh := (top x (by simp)).resolve_left (q.same p)
  obtain ⟨w,l,a,c,hw,wl,e,_⟩ := bridgeReturn v p zh (fun _ dy yx ↦ n ⟨u,_,dy,yx⟩) xh
  have k := S.k
  have t := top w (Finset.mem_insert_of_mem (fin.mem_toFinset.mpr ⟨⟨a,l,c,wl⟩,e⟩))
  rw [flip M k hw] at t
  unfold Red Blue at *
  omega

theorem infiniteDegree (u : S.A x) : Set.Infinite {t | S.A t ∧ Red (M.L x t)} := by
  by_cases a : S.Upper x
  · have n : ¬ S.swap.Upper x := by
      obtain ⟨_,v,ov,vx⟩ := a
      rintro ⟨_,y,oy,yx⟩
      exact tri S.k vx ((flip M (br S.k) yx).trans (bd S.k)) (S.cross oy ov)
    exact fun fin ↦ (lowerNeighbours (S := S.swap) u n) (fin.subset fun _ t ↦ ⟨t.1.1,t.2⟩)
  exact fun fin ↦ (lowerNeighbours u a) (fin.subset fun _ t ↦ ⟨t.1.1,t.2⟩)

/-- The missing direction of a point in a separating block is unique. -/
theorem uniqueRole {e} (p : S.Role x d) (q : S.Role x e) : d = e := by
  obtain ⟨t,a,r⟩ := (infiniteDegree p.1).nonempty
  have := p.2.2 t a
  have := q.2.2 t a
  have f := p.red
  have g := q.red
  unfold Red at *
  omega

/-- Any two-sided split is maximal as a block. -/
theorem maximal {B : X → Prop} (i : ∀ z, S.A z → B z) (a : Block M B) (v : B x) : S.A x := by
  obtain ⟨d,r,miss⟩ := a x v
  rcases S.cover x with e|e|e
  · exact e
  · obtain ⟨y,p⟩ := S.hi
    obtain ⟨t,u,_,f⟩ := respond p e r
    exact (miss _ (i _ u) f).elim
  obtain ⟨y,p⟩ := S.lo
  obtain ⟨t,u,_,f⟩ := respond (S := S.swap) p e r
  exact (miss _ (i _ u) f).elim

end RACatalog.S0N2.RA79.Deletion.Split

namespace RACatalog.S0N2.RA79

variable {X : Type*} {M : code.Rep X} {A : X → Prop}

/-- A failed reachability test provides a single cut by taking all
vertices reachable from x as the upper part. -/
theorem splitOfFailure (a : Block M A) {x y} (ox : ¬ A x) (oy : ¬ A y)
    (fail : ¬ OutsidePath M A 3 x y) :
    ∃ S : Deletion.Split M 3, S.A = A ∧ S.D x ∧ S.C y := by
  classical
  refine ⟨⟨A,fun t ↦ ¬ A t ∧ ¬ OutsidePath M A 3 x t,
    fun t ↦ ¬ A t ∧ OutsidePath M A 3 x t,.inl rfl,a,fun t ↦ by tauto,
    fun m ↦ m.1,fun m ↦ m.1,⟨y,oy,fail⟩,⟨x,ox,.refl⟩,?_⟩,rfl,⟨ox,.refl⟩,oy,fail⟩
  intro s t u v
  exact OutsidePath.strict (.inl rfl) u.1 v.1
    (fun p ↦ u.2 (Relation.ReflTransGen.trans v.2 p))

theorem separatingDegree (a : Block M A) {x y} (ox : ¬ A x) (oy : ¬ A y)
    (fail : ¬ OutsidePath M A 3 x y) :
    ∀ z, A z → Set.Infinite {t | A t ∧ Red (M.L z t)} := by
  obtain ⟨S,rfl,_⟩ := splitOfFailure a ox oy fail
  exact fun _ h ↦ Deletion.Split.infiniteDegree (S := S) h

end RACatalog.S0N2.RA79
