/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LimitCells
public import Solution.Theory.RA79.FinitePages

/-! # The opposite-end neighbours of a limit form a complete bipartite graph -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C D : X → Prop} {b : ℕ}
  (free : ∀ x y c d, ¬ HalfGraph M x y c d) (fin : Set.Finite {D | Limit M D})

private theorem externalPair (a : Limit M A) (free : ∀ x y c d, ¬ HalfGraph M x y c d)
    (fin : Set.Finite {D | Limit M D}) :
    ∃ x p q, Cell M A x ∧ ¬ A p ∧ ¬ A q ∧ M.L x p = 1 ∧ M.L x q = 2 := by
  classical
  let bad (x : X) := ∃ d, Red d ∧ ∀ y, M.L x y = d → y ∈ (∅ : Finset X) ∨ A y
  have f : Set.Finite {x | bad x} := finiteSide M ∅ (fun _ h ↦ h) a.allFrom.block
  obtain ⟨x,o,h,_⟩ := (a.cellTest free fin).fromLimit a f.toFinset
  have pick (d) (r : Red d) : ∃ y, ¬ A y ∧ M.L x y = d := by
    by_contra! fail
    exact o (f.mem_toFinset.mpr ⟨d,r,fun y e ↦ .inr (by_contra fun n ↦ fail y n e)⟩)
  obtain ⟨p,u,e⟩ := pick 1 (.inl rfl)
  obtain ⟨q,v,g⟩ := pick 2 (.inr rfl)
  exact ⟨x,p,q,h,u,v,e,g⟩

include free fin in
private theorem orderedCentre (blue : b = 3 ∨ b = 4) (a : EndLimit M A (7 - b))
    (d : EndLimit M D b) (adj : From M A D) :
    ∃ C, Centre M A D C ∧ ∀ u y, ¬ D u → ¬ C u → ¬ A y → ¬ C y → M.L y u ≠ b := by
  rcases blue with rfl|rfl
  · obtain ⟨C,_,o,_,c⟩ := chooseCentre free fin a d adj true
    exact ⟨C,c,o⟩
  obtain ⟨C,_,o,_,c⟩ := chooseCentre free fin d a ((contact free a.limit d.limit).mp adj) false
  exact ⟨C,c,fun u y p q r s e ↦ o y u r s p q (flip M (.inr rfl) e)⟩

private theorem excludes {x p q : X} {d : ℕ} (a : Block M A) (h : A x)
    (r : Red d) (e : M.L x p = d) (g : M.L x q = 3 - d) (u : A p) : ¬ A q := by
  intro v
  obtain ⟨t,rt,n⟩ := a _ h
  have l := n _ u
  have k := n _ v
  unfold Red at r rt
  omega

include free fin in
/-- If D misses the external neighbour q, its middle support must
contain q. A sufficiently extreme h of the opposite sign then belongs
to D by the comparison of the two exclusive parts. -/
private theorem acrossEnds {x p q h : X} {t : ℕ} (blue : b = 3 ∨ b = 4)
    (a : EndLimit M A (7 - b)) (d : EndLimit M D b) (dx : D x) (cx : Cell M A x)
    (ap : ¬ A p) (aq : ¬ A q) (r : Red t) (e : M.L x p = t) (g : M.L x q = 3 - t)
    (dq : ¬ D q) (u : M.L x h = t) (v : Red (M.L p h) ∨ M.L p h = b) : D h := by
  obtain ⟨C,c,o⟩ := orderedCentre free fin blue a d ((cx.2 _ d.limit).mp dx)
  have k := (cx.2 C c.right.limit).mpr c.adjacent
  have cq := ((c.cover q).resolve_left aq).resolve_left dq
  have cp := mt (excludes c.right.block k r e g) (not_not.mpr cq)
  have ch := mt (excludes c.right.block k r u g) (not_not.mpr cq)
  exact by_contra fun n ↦ o h p n ch ap cp (v.resolve_left (comparable M r e u))

include free fin in
private theorem endSplit {x p q : X} (blue : b = 3 ∨ b = 4) (a : EndLimit M A (7 - b))
    (cx : Cell M A x) (ap : ¬ A p) (aq : ¬ A q) (e : M.L x p = 1) (g : M.L x q = 2)
    (d : EndLimit M D b) (ad : From M A D) : D p ↔ ¬ D q := by
  obtain ⟨C,c,_⟩ := orderedCentre free fin blue a d ad
  refine ⟨excludes c.left.block ((cx.2 _ d.limit).mpr ad) (.inl rfl) e g,fun nq ↦ ?_⟩
  by_contra np
  have k := (cx.2 C c.right.limit).mpr c.adjacent
  exact excludes c.right.block k (.inl rfl) e g
    (((c.cover p).resolve_left ap).resolve_left np) (((c.cover q).resolve_left aq).resolve_left nq)

include free fin in
private theorem endLinkAt {x p q : X} (blue : b = 3 ∨ b = 4)
    (a : EndLimit M A (7 - b)) (cx : Cell M A x) (ap : ¬ A p) (aq : ¬ A q)
    (e : M.L x p = 1) (g : M.L x q = 2) (l : EndLimit M B b) (ab : From M A B)
    (d : EndLimit M D b) (ad : From M A D) : From M B D ↔ (B p ↔ ¬ D p) := by
  classical
  obtain ⟨F,f⟩ := l.limit.cellTest free fin
  obtain ⟨h,o,s⟩ := l (F ∪ {x,p,q})
  have ch := f h (fun m ↦ o (Finset.mem_union_left _ m))
    (fun t m ↦ (s t (Finset.mem_union_left _ m)).1)
  have r := (s x (by simp)).1.mp ((cx.2 B l.limit).mpr ab)
  have dx := (cx.2 D d.limit).mpr ad
  rw [← ch.2 D d.limit]
  have bp := endSplit free fin blue a cx ap aq e g l ab
  have dp := endSplit free fin blue a cx ap aq e g d ad
  rcases r with u|u
  · have n : ¬ B p := mt (s p (by simp)).1.mp (comparable M (.inl rfl) e u)
    have hd : D h ↔ ¬ D q :=
      ⟨excludes d.limit.allFrom.block dx (.inl rfl) u g,
        fun z ↦ acrossEnds free fin blue a d dx cx ap aq (.inl rfl) e g z u (s p (by simp)).2⟩
    tauto
  have n : ¬ B q := mt (s q (by simp)).1.mp (comparable M (.inr rfl) g u)
  have hd : D h ↔ ¬ D p :=
    ⟨excludes d.limit.allFrom.block dx (.inr rfl) u e,
      fun z ↦ acrossEnds free fin blue a d dx cx aq ap (.inr rfl) g e z u (s q (by simp)).2⟩
  tauto

include free fin in
/-- Colour the opposite-end neighbours of A by membership of one fixed
point p. Both colours occur. Two such neighbours are adjacent exactly
when their colours differ. -/
theorem EndLimit.bipartiteLink (blue : b = 3 ∨ b = 4) (a : EndLimit M A (7 - b)) :
    ∃ p, (∃ B, EndLimit M B b ∧ From M A B ∧ B p) ∧
      (∃ D, EndLimit M D b ∧ From M A D ∧ ¬ D p) ∧
      ∀ B D, EndLimit M B b → From M A B → EndLimit M D b → From M A D →
        (From M B D ↔ (B p ↔ ¬ D p)) := by
  obtain ⟨x,p,q,cx,ap,aq,e,g⟩ := externalPair a.limit free fin
  obtain ⟨B,l,bx,nq⟩ := privateEnd (M := M) (x := x) (y := q) (.inr g) blue
  obtain ⟨D,d,dx,np⟩ := privateEnd (M := M) (x := x) (y := p) (.inl e) blue
  have ab := (cx.2 B l.limit).mp bx
  exact ⟨p,⟨B,l,ab,(endSplit free fin blue a cx ap aq e g l ab).mpr nq⟩,
    ⟨D,d,(cx.2 D d.limit).mp dx,np⟩,fun _ _ ↦ endLinkAt free fin blue a cx ap aq e g⟩

include free fin in
/-- An edge joining opposite ends always lies in a triangle, with the
third vertex at the same end as B. -/
theorem EndLimit.linkTriangle (blue : b = 3 ∨ b = 4) (a : EndLimit M A (7 - b))
    (l : EndLimit M B b) (ab : From M A B) :
    ∃ D, EndLimit M D b ∧ From M A D ∧ From M B D := by
  obtain ⟨p,⟨D,d,ad,u⟩,⟨C,c,ac,v⟩,adj⟩ := EndLimit.bipartiteLink free fin blue a
  by_cases h : B p
  · exact ⟨_,c,ac,(adj B C l ab c ac).mpr (iff_of_true h v)⟩
  exact ⟨_,d,ad,(adj B D l ab d ad).mpr (iff_of_false h (not_not.mpr u))⟩

/-- The intersection of adjacent supports contains no red edge. -/
theorem From.independentIntersection (ab : From M A B) (l : Limit M B) :
    Independent M (fun x ↦ A x ∧ B x) := by
  classical
  intro x y u v r
  obtain ⟨z,_,bz,e⟩ := ab {x,y}
  obtain ⟨w,_,g⟩ := l {x,y,z}
  have p := cyc r rfl ((e x (by simp)).mp u.1) ((e y (by simp)).mp v.1)
  have q := cyc r rfl ((g x (by simp)).mp u.2) ((g y (by simp)).mp v.2)
  exact comparable M r p.2 q.2 ((g z (by simp)).mp bz)

include free fin in
/-- Two opposite-end neighbours that are nonadjacent have a common
neighbour in the other part of the complete bipartite graph. -/
private theorem samePart (blue : b = 3 ∨ b = 4) (a : EndLimit M A (7 - b))
    (l : EndLimit M B b) (d : EndLimit M D b) (ab : From M A B) (ad : From M A D)
    (n : ¬ From M B D) :
    ∃ C, EndLimit M C b ∧ From M A C ∧ From M B C ∧ From M D C := by
  obtain ⟨p,⟨U,u,au,i⟩,⟨V,v,av,j⟩,adj⟩ := EndLimit.bipartiteLink free fin blue a
  have eq := mt (adj B D l ab d ad).mpr n
  by_cases h : B p
  · exact ⟨_,v,av,(adj B V l ab v av).mpr (by tauto),(adj D V d ad v av).mpr (by tauto)⟩
  exact ⟨_,u,au,(adj B U l ab u au).mpr (by tauto),(adj D U d ad u au).mpr (by tauto)⟩

include free fin in
/-- An actual red edge between cells at the same end must be a quotient
edge as soon as the first endpoint has a neighbour of the opposite sign
outside its own support. -/
theorem EndLimit.sameEndEdge {x y q : X} (blue : b = 3 ∨ b = 4)
    (a : EndLimit M A (7 - b)) (l : EndLimit M B (7 - b))
    (cx : Cell M A x) (cy : Cell M B y) (r : Red (M.L x y))
    (aq : ¬ A q) (g : M.L x q = 3 - M.L x y) : From M A B := by
  by_contra n
  have ay := mt (cy.2 A a.limit).mp (mt (contact free a.limit l.limit).mpr n)
  obtain ⟨D,d,dx,dq⟩ := privateEnd (M := M) (x := x) (y := q) (g.symm ▸ rr r) blue
  have ad := (cx.2 D d.limit).mp dx
  obtain ⟨K,k,_⟩ := orderedCentre free fin blue a d ad
  have kq := ((k.cover q).resolve_left aq).resolve_left dq
  have kx := (cx.2 K k.right.limit).mpr k.adjacent
  have ky : ¬ K y := fun h ↦ excludes k.right.block kx r rfl g h kq
  have dy := ((k.cover y).resolve_left ay).resolve_right ky
  have bToD := (cy.2 D d.limit).mp dy
  have d' : EndLimit M D (7 - (7 - b)) := by rwa [bd blue]
  obtain ⟨C,c,dc,ac,bc⟩ := samePart free fin (show 7 - b = 3 ∨ 7 - b = 4 by omega) d' a l
    ((contact free a.limit d.limit).mp ad) ((contact free l.limit d.limit).mp bToD) n
  exact dc.independentIntersection c.limit _ _
    ⟨dx,(cx.2 C c.limit).mpr ac⟩ ⟨dy,(cy.2 C c.limit).mpr bc⟩ r

include free fin in
theorem EndLimit.cofiniteEdges (blue : b = 3 ∨ b = 4) (a : EndLimit M A (7 - b)) :
    ∃ E : Finset X, ∀ x ∉ E, Cell M A x → ∀ B, EndLimit M B (7 - b) →
      ∀ y, Cell M B y → Red (M.L x y) → From M A B := by
  classical
  let bad (x : X) := ∃ d, Red d ∧ ∀ y, M.L x y = d → y ∈ (∅ : Finset X) ∨ A y
  have f : Set.Finite {x | bad x} := finiteSide M ∅ (fun _ h ↦ h) a.limit.allFrom.block
  refine ⟨f.toFinset,fun x o cx B l y cy r ↦ ?_⟩
  by_contra n
  exact o (f.mem_toFinset.mpr ⟨_,rr r,fun q e ↦ .inr
    (by_contra fun h ↦ n (EndLimit.sameEndEdge free fin blue a l cx cy r h e))⟩)

/-- Two points of a support have infinitely many common red neighbours. -/
theorem Limit.infinitePages {x t : X} (a : Limit M A) (u : A x) (v : A t) :
    Set.Infinite {z | Page M x t z} := by
  classical
  intro f
  obtain ⟨z,o,e⟩ := a (insert x (insert t f.toFinset))
  exact o (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (f.mem_toFinset.mpr ⟨(e _ (by simp)).mp u,(e _ (by simp)).mp v⟩)))

include free fin in
/-- Finite-page neighbours are on the centre side of the return.
External neighbours of a given sign are on the opposite side for a
suitable choice of the other end. -/
theorem EndLimit.pageOrder {x p q t : X} {s : ℕ} (blue : b = 3 ∨ b = 4)
    (a : EndLimit M A (7 - b)) (cx : Cell M A x) (ap : ¬ A p) (aq : ¬ A q)
    (r : Red s) (e : M.L x p = s) (g : M.L x q = 3 - s)
    (f : Set.Finite {z | Page M x t z}) : A t ∧ M.L p t ≠ b := by
  obtain ⟨D,d,dx,dq⟩ := privateEnd (M := M) (x := x) (y := q) (g.symm ▸ rr r) blue
  obtain ⟨K,k,o⟩ := orderedCentre free fin blue a d ((cx.2 _ d.limit).mp dx)
  have kq := ((k.cover q).resolve_left aq).resolve_left dq
  have kx := (cx.2 K k.right.limit).mpr k.adjacent
  have kp : ¬ K p := fun h ↦ excludes k.right.block kx r e g h kq
  have dt : ¬ D t := fun h ↦ d.limit.infinitePages dx h f
  have kt : ¬ K t := fun h ↦ k.right.limit.infinitePages kx h f
  exact ⟨(k.cover t).resolve_right (not_or.mpr ⟨dt,kt⟩),o t p dt kt ap kp⟩

include free fin in
/-- A single unsigned support cannot occur at both ends. The two
comparisons of p and t would have to be opposite. -/
theorem EndLimit.separate (low : EndLimit M A 4) (high : EndLimit M A 3) : False := by
  classical
  let bad (x : X) := ∃ d, Red d ∧ ∀ y, M.L x y = d → y ∈ (∅ : Finset X) ∨ A y
  have f : Set.Finite {x | bad x} := finiteSide M ∅ (fun _ h ↦ h) low.limit.allFrom.block
  have v := cofiniteFinitePages fin ∅
  obtain ⟨x,o,cx,_⟩ := (low.limit.cellTest free fin).fromLimit low.limit
    (f.toFinset ∪ v.toFinset)
  have pick (d) (r : Red d) : ∃ y, ¬ A y ∧ M.L x y = d := by
    by_contra! fail
    exact o (Finset.mem_union_left _ (f.mem_toFinset.mpr
      ⟨d,r,fun y e ↦ .inr (by_contra fun n ↦ fail y n e)⟩))
  obtain ⟨p,ap,e⟩ := pick 1 (.inl rfl)
  obtain ⟨q,aq,g⟩ := pick 2 (.inr rfl)
  have good := mt v.mem_toFinset.mpr (show x ∉ v.toFinset from
    fun m ↦ o (Finset.mem_union_right _ m))
  simp only [Set.mem_ofPred_eq, not_not] at good
  obtain ⟨t,_,u,w,_⟩ := good 1 (.inl rfl)
  obtain ⟨at',n⟩ := EndLimit.pageOrder free fin (.inl rfl) low cx ap aq (.inl rfl) e g w
  have m := (EndLimit.pageOrder free fin (.inr rfl) high cx ap aq (.inl rfl) e g w).2
  have ne := mt (M.eq_zero_iff p t).mp (show p ≠ t from fun h ↦ ap (h ▸ at'))
  have nr := comparable M (.inl rfl) e u
  have lt : M.L p t < 5 := M.lt _ _
  unfold Red at nr
  omega

end RACatalog.S0N2.RA79.PageCover
