/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Contacts

/-!
# Wall intersections in 79₈₃

Without a half-graph, contact between limiting columns is reciprocal.
If three walls had pairwise finite intersections, then in the partition
of any one frame each of the other two would have to realize its column
in a different class from the first frame and the other one. This would
give a perfect matching on three vertices.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Frame

variable {X : Type*} {M : code.Rep X} (P Q R : Frame M)

/-- Arbitrarily accurate realizations in a class give common red
neighbours in that class for any finite part of the wall. -/
theorem oftenRich {A : X → Prop} (o : P.Often A) : RichIn M P.W A := by
  intro F
  obtain ⟨x,l,a,e⟩ := o F
  refine ⟨x,?_,a,fun t h w ↦ by rw [e _ h]; exact P.fw _ w⟩
  intro f
  have z := (e x f).trans (P.fl _ l)
  rw [M.L_self] at z
  have := P.blue
  omega

theorem finiteWallOfOften (n : ¬ Nested M) (o : P.Often Q.W) :
    Set.Finite {x | P.W x ∧ Q.W x} :=
  (overlap M n Q.richW (P.oftenRich o)).subset (fun _ a ↦ a.symm)

theorem oftenLower : P.Often P.L := by
  intro F
  obtain ⟨x,l,e⟩ := P.frequent F
  exact ⟨x,l,l,e⟩

theorem oftenCover : P.Often Q.L ∨ P.Often Q.H ∨ P.Often Q.W := by
  classical
  by_contra! n
  unfold Often at n
  push Not at n
  obtain ⟨⟨A,a⟩,⟨B,b⟩,C,c⟩ := n
  obtain ⟨x,l,e⟩ := P.frequent (A ∪ B ∪ C)
  rcases Q.cover x with p|p|p
  · obtain ⟨t,h,d⟩ := a x l p
    exact d (e _ (by simp [h]))
  · obtain ⟨t,h,d⟩ := b x l p
    exact d (e _ (by simp [h]))
  · obtain ⟨t,h,d⟩ := c x l p
    exact d (e _ (by simp [h]))

variable (none : ∀ x y a b, ¬ HalfGraph M x y a b)

include none in
theorem reciprocalWall (o : P.Often Q.W) : Q.Often P.W := by
  classical
  obtain ⟨E,t⟩ := P.commonContactTest none o
  intro F
  obtain ⟨x,l,e⟩ := Q.frequent (E ∪ F)
  exact ⟨x,l,t x (fun y h _ w ↦ by
    rw [e _ (Finset.mem_union_left _ h)]
    exact Q.fw _ w),fun y h ↦ e _ (Finset.mem_union_right _ h)⟩

include none in
theorem commonWallOfOften {A : X → Prop} (rich : Rich M A)
    (p : P.Often A) (q : Q.Often A) : Set.Infinite {x | P.W x ∧ Q.W x} := by
  classical
  let S (i : Bool) := if i then P else Q
  have both : ∀ i, (S i).Often A := by
    intro i
    cases i
    · exact q
    · exact p
  apply (richInCommonWalls none S rich both).inf.mono
  intro x h
  simp only [Set.mem_ofPred_eq] at h
  exact ⟨h true,h false⟩

include none in
theorem oppositeClasses (pq : Set.Finite {x | P.W x ∧ Q.W x})
    (pr : Set.Finite {x | P.W x ∧ R.W x}) (qr : Set.Finite {x | Q.W x ∧ R.W x}) :
    (Q.Often P.W ↔ ¬ R.Often P.W) := by
  have q := (Q.oftenCover P).resolve_left
    (fun a ↦ P.commonWallOfOften Q none P.richL P.oftenLower a pq)
  have r := (R.oftenCover P).resolve_left
    (fun a ↦ P.commonWallOfOften R none P.richL P.oftenLower a pr)
  exact ⟨fun a b ↦ Q.commonWallOfOften R none P.richW a b qr,
    fun b ↦ q.resolve_left (fun a ↦
      Q.commonWallOfOften R none P.richH a (r.resolve_right b) qr)⟩

include none in
/-- For arbitrary three limiting frames, at least two walls have
infinitely many common points. -/
theorem threeWalls : Set.Infinite {x | P.W x ∧ Q.W x} ∨
    Set.Infinite {x | P.W x ∧ R.W x} ∨ Set.Infinite {x | Q.W x ∧ R.W x} := by
  by_contra! n
  obtain ⟨pq,pr,qr⟩ := n
  have qp : Set.Finite {x | Q.W x ∧ P.W x} := pq.subset (fun _ h ↦ h.symm)
  have rp : Set.Finite {x | R.W x ∧ P.W x} := pr.subset (fun _ h ↦ h.symm)
  have rq : Set.Finite {x | R.W x ∧ Q.W x} := qr.subset (fun _ h ↦ h.symm)
  have a := P.oppositeClasses Q R none pq pr qr
  have b := Q.oppositeClasses P R none qp qr pr
  have c := R.oppositeClasses P Q none rp rq pq
  have x := P.reciprocalWall Q none
  have y := P.reciprocalWall R none
  have z := Q.reciprocalWall R none
  have x' := Q.reciprocalWall P none
  have y' := R.reciprocalWall P none
  have z' := R.reciprocalWall Q none
  tauto

/-- The two cuts exclude reciprocally opposite blue classes when the
orientations agree. -/
theorem notBothUpper (eq : P.b = Q.b) (p : P.Often Q.H) (q : Q.Often P.H) : False := by
  obtain ⟨x,l,h,_⟩ := p ∅
  obtain ⟨y,_,u,e⟩ := q {x}
  have t := (e _ (Finset.mem_singleton_self x)).trans (Q.fh _ h)
  have := P.blue
  apply P.cut y x u l
  rw [flip M (show 7-Q.b = 3 ∨ 7-Q.b = 4 by omega) t]
  omega

theorem oftenLowerInfinite (p : P.Often Q.L) : Set.Infinite {x | P.L x ∧ Q.L x} := by
  classical
  intro fin
  obtain ⟨x,l,t,e⟩ := p fin.toFinset
  have m := (e _ (fin.mem_toFinset.mpr ⟨l,t⟩)).trans (P.fl _ l)
  rw [M.L_self] at m
  have := P.blue
  omega

theorem finiteWallOfSmall (n : ¬ Nested M) (eq : P.b = Q.b)
    (small : Set.Finite {x | P.L x ∧ Q.L x}) : Set.Finite {x | P.W x ∧ Q.W x} := by
  have p := (P.oftenCover Q).resolve_left (fun t ↦ P.oftenLowerInfinite Q t small)
  have q := (Q.oftenCover P).resolve_left
    (fun t ↦ Q.oftenLowerInfinite P t (small.subset (fun _ h ↦ h.symm)))
  rcases p with u | w
  · exact (Q.finiteWallOfOften P n (q.resolve_left (P.notBothUpper Q eq u))).subset
      (fun _ h ↦ h.symm)
  exact P.finiteWallOfOften Q n w

include none in
theorem finiteWallIff (n : ¬ Nested M) (eq : P.b = Q.b) :
    Set.Finite {x | P.W x ∧ Q.W x} ↔ P.Often Q.W := by
  refine ⟨fun fin ↦ ?_,P.finiteWallOfOften Q n⟩
  have p := (P.oftenCover Q).resolve_left
    (fun o ↦ P.commonWallOfOften Q none Q.richL o Q.oftenLower fin)
  have q := (Q.oftenCover P).resolve_left
    (fun o ↦ P.commonWallOfOften Q none P.richL P.oftenLower o fin)
  exact p.elim (fun u ↦ Q.reciprocalWall P none (q.resolve_left (P.notBothUpper Q eq u))) id

private theorem oftenUpperTrans (n : ¬ Nested M) (eq : Q.b = R.b)
    (large : Set.Infinite {x | P.W x ∧ R.W x}) (a : P.Often Q.H) (b : Q.Often R.H) :
    P.Often R.H := by
  classical
  have no : ¬ P.Often R.W := fun t ↦ large (P.finiteWallOfOften R n t)
  unfold Often at no
  push Not at no
  obtain ⟨E,c⟩ := no
  intro F
  obtain ⟨x,l,h,e⟩ := a (E ∪ F)
  have nw : ¬ R.W x := by
    intro w
    obtain ⟨t,i,d⟩ := c x l w
    exact d (e t (Finset.mem_union_left _ i))
  refine ⟨x,l,((R.cover x).resolve_left ?_).resolve_right nw,
    fun t i ↦ e t (Finset.mem_union_right _ i)⟩
  intro u
  obtain ⟨y,_,v,w⟩ := b {x}
  have t := (w x (Finset.mem_singleton_self x)).trans (Q.fh _ h)
  apply R.cut y x v u
  have := R.blue
  rw [flip M (show 7-Q.b = 3 ∨ 7-Q.b = 4 by omega) t]
  omega

private theorem terminal {ι : Type*} [Finite ι] [Nonempty ι] (r : ι → ι → Prop)
    (irr : ∀ i, ¬ r i i) (trans : ∀ i j k, r i j → r j k → r i k) :
    ∃ i, ∀ j, ¬ r i j := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ F : Finset ι, ∃ i, ∀ j ∈ F, ¬ r i j by
    obtain ⟨i,t⟩ := this Finset.univ
    exact ⟨i,fun j ↦ t _ (Finset.mem_univ j)⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary ι,by simp⟩
  | @insert a F _ ih =>
    obtain ⟨i,t⟩ := ih
    by_cases h : r i a
    · refine ⟨a,fun j u ↦ ?_⟩
      rcases Finset.mem_insert.mp u with rfl | v
      · exact irr _
      exact fun e ↦ t _ v (trans i a j h e)
    refine ⟨i,fun j u ↦ ?_⟩
    rcases Finset.mem_insert.mp u with rfl | v
    · exact h
    exact t _ v

/-- For frames with one orientation, pairwise infinite wall intersections
ensure that some lower class receives arbitrarily accurate realizations
of every frame. A second frame realizes its column in every lower class. -/
theorem upperEndpoints {ι : Type*} [Finite ι] [Nonempty ι] (S : ι → Frame M)
    (n : ¬ Nested M) (eq : ∀ i j, (S i).b = (S j).b)
    (large : ∀ i j, Set.Infinite {x | (S i).W x ∧ (S j).W x}) :
    (∃ i, ∀ j, (S j).Often (S i).L) ∧
      ∃ i, (S i).Often (fun x ↦ ∀ j, (S j).L x) := by
  classical
  let r (i j : ι) := (S i).Often (S j).H
  have irr (i) : ¬ r i i := fun h ↦ (S i).notBothUpper (S i) rfl h h
  have trans (i j k) : r i j → r j k → r i k :=
    (S i).oftenUpperTrans (S j) (S k) n (eq j k) (large i k)
  have nw (i j) : ¬ (S i).Often (S j).W :=
    fun h ↦ large i j ((S i).finiteWallOfOften (S j) n h)
  constructor
  · obtain ⟨i,h⟩ := terminal (fun i j ↦ r j i) irr
      (fun i j k a b ↦ trans k j i b a)
    exact ⟨i,fun j ↦ ((S j).oftenCover (S i)).resolve_right
      (fun t ↦ nw j i (t.resolve_left (h j)))⟩
  obtain ⟨i,h⟩ := terminal r irr trans
  have miss (j) : ¬ (S i).Often (fun x ↦ ¬ (S j).L x) := by
    intro g
    have b : ¬ (S i).Often (S j).H := h j
    have c := nw i j
    unfold Often at b c
    push Not at b c
    obtain ⟨A,u⟩ := b
    obtain ⟨B,v⟩ := c
    obtain ⟨x,l,d,e⟩ := g (A ∪ B)
    rcases ((S j).cover x).resolve_left d with y|y
    · obtain ⟨t,f,z⟩ := u x l y
      exact z (e _ (Finset.mem_union_left _ f))
    obtain ⟨t,f,z⟩ := v x l y
    exact z (e _ (Finset.mem_union_right _ f))
  unfold Often at miss
  push Not at miss
  choose E test using miss
  let := Fintype.ofFinite ι
  refine ⟨i,fun F ↦ ?_⟩
  obtain ⟨x,l,e⟩ := (S i).frequent (F ∪ Finset.univ.biUnion E)
  refine ⟨x,l,fun j ↦ ?_,fun t f ↦ e _ (Finset.mem_union_left _ f)⟩
  by_contra d
  obtain ⟨t,f,z⟩ := test j x l d
  exact z (e _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,f⟩)))

include none in
/-- Pairwise infinite wall intersections imply infinite total intersections
both for the walls and for the normalized lower classes. -/
theorem commonIntersections {ι : Type*} [Finite ι] [Nonempty ι] (S : ι → Frame M)
    (n : ¬ Nested M) (eq : ∀ i j, (S i).b = (S j).b)
    (large : ∀ i j, Set.Infinite {x | (S i).W x ∧ (S j).W x}) :
    Set.Infinite {x | ∀ i, (S i).W x} ∧ Set.Infinite {x | ∀ i, (S i).L x} := by
  obtain ⟨⟨i,h⟩,j,k⟩ := upperEndpoints S n eq large
  exact ⟨(richInCommonWalls none S (S i).richL h).inf,((S j).oftenRich k).inf⟩

include none in
/-- Even without assuming pairwise intersections in advance, this applies
to the family of all frames sharing a prescribed rich set of realizations. -/
theorem commonSidesOfOften {ι : Type*} [Finite ι] [Nonempty ι] (S : ι → Frame M)
    (n : ¬ Nested M) (eq : ∀ i j, (S i).b = (S j).b)
    {A : X → Prop} (rich : Rich M A) (often : ∀ i, (S i).Often A) :
    Set.Infinite {x | ∀ i, (S i).L x} :=
  (commonIntersections none S n eq
    (fun i j ↦ (S i).commonWallOfOften (S j) none rich (often i) (often j))).2

include none in
/-- For any finite family with the same orientation, three groups
suffice to obtain infinite intersections of both the walls and the lower
classes within every nonempty group. -/
theorem threeGroups {ι : Type*} [Finite ι] [Nonempty ι] (S : ι → Frame M)
    (n : ¬ Nested M) (eq : ∀ i j, (S i).b = (S j).b) :
    ∃ c : ι → Fin 3, ∀ d, (∃ i, c i = d) →
      Set.Infinite {x | ∀ i, c i = d → (S i).W x} ∧
      Set.Infinite {x | ∀ i, c i = d → (S i).L x} := by
  classical
  let T := S (Classical.arbitrary ι)
  let A (d : Fin 3) := if d = 0 then T.L else if d = 1 then T.H else T.W
  have rich (d) : Rich M (A d) := by
    unfold A
    split
    · exact T.richL
    split
    · exact T.richH
    exact T.richW
  have pick (i) : ∃ d, (S i).Often (A d) := by
    rcases (S i).oftenCover T with t|t|t
    · exact ⟨0,t⟩
    · exact ⟨1,t⟩
    · exact ⟨2,t⟩
  choose c o using pick
  refine ⟨c,fun d h ↦ ?_⟩
  let J := {i // c i = d}
  have : Nonempty J := ⟨⟨h.choose,h.choose_spec⟩⟩
  have often (i : J) : (S i.val).Often (A d) := by rw [← congrArg A i.property]; exact o _
  obtain ⟨w,l⟩ := commonIntersections none (fun i : J ↦ S i.val) n
    (fun i j ↦ eq i.val j.val) (fun i j ↦
      (S i.val).commonWallOfOften (S j.val) none (rich d) (often i) (often j))
  constructor
  · apply w.mono
    intro x t i e
    exact t ⟨i,e⟩
  apply l.mono
  intro x t i e
  exact t ⟨i,e⟩

end RACatalog.S0N2.RA79.Frame
