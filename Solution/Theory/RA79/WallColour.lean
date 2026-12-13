/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.WallOverlap

/-!
# Two colours for the finite intersections of walls

For frames arising from returns one can realize the common red contacts of
the normalized lower class arbitrarily low. These witnesses also belong to
the wall of any frame of the same orientation sharing infinitely many lower
points. This yields transitivity of infinite wall intersection for each
orientation and controls how the two orientations interact.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Frame

variable {X : Type*} {M : code.Rep X} (P Q R : Frame M)

/-- Common contacts of the lower class may be chosen arbitrarily low in
the orientation of the frame. -/
def LowContacts :=
  ∀ F : Finset X, ∃ z, (∀ x ∈ F, P.L x → Red (M.L x z)) ∧
    ∀ x ∈ F, Red (M.L x z) ∨ M.L x z = 7 - P.b

theorem lowContactsOfReturns {l h w : Finset X → X}
    (ret : ∀ F, Return M F (l F) (h F) (w F))
    (hit : ∀ F : Finset X, ∃ D : Finset X, F ⊆ D ∧ ∀ x ∈ F, M.L x (w D) = P.f x) :
    P.LowContacts := by
  intro F
  obtain ⟨D,s,e⟩ := hit F
  rcases P.blue with b|b
  · exact ⟨l D,fun x i a ↦ ((ret D).sides (s i)).1 ((e x i).trans ((P.fl x a).trans b)),
      fun x i ↦ by rw [b]; exact (ret D).low x (s i)⟩
  exact ⟨h D,fun x i a ↦ ((ret D).sides (s i)).2 ((e x i).trans ((P.fl x a).trans b)),
    fun x i ↦ by rw [b]; exact (ret D).high x (s i)⟩

/-- Two walls have only finitely many common points. -/
def Far := Set.Finite {x | P.W x ∧ Q.W x}

theorem Far.symm {P Q : Frame M} (h : P.Far Q) : Q.Far P :=
  Set.Finite.subset h (fun _ e ↦ e.symm)

variable (none : ∀ x y a b, ¬ HalfGraph M x y a b) (n : ¬ Nested M)

include none in
theorem noFarTriple (a : P.Far Q) (b : P.Far R) (c : Q.Far R) : False :=
  (P.threeWalls Q R none).elim (fun h ↦ h a) (fun h ↦ h.elim (fun t ↦ t b) (fun t ↦ t c))

include none n in
theorem lowerTest (eq : P.b = Q.b) (large : Set.Infinite {x | P.L x ∧ Q.L x}) :
    ∃ E : Finset X, ∀ z, (∀ x ∈ E, P.L x → Red (M.L x z)) →
      (∀ x ∈ E, Red (M.L x z) ∨ M.L x z = 7 - P.b) → Q.W z := by
  classical
  obtain ⟨A,t⟩ := Q.commonContactTest none Q.oftenLower
  by_contra! bad
  have many : RichIn M P.L Q.L := by
    intro F
    obtain ⟨z,r,e,w⟩ := bad (A ∪ F)
    have out : z ∉ F := by
      intro f
      have u := e z (Finset.mem_union_right _ f)
      rw [M.L_self] at u
      have := P.blue
      unfold Red at u
      omega
    have nh : ¬ Q.H z := by
      intro h
      apply w
      apply t
      intro x i l _
      refine (e x (Finset.mem_union_left _ i)).resolve_right fun u ↦ ?_
      have := P.blue
      apply Q.cut z x h l
      rw [flip M (show 7-P.b = 3 ∨ 7-P.b = 4 by omega) u]
      omega
    exact ⟨z,out,(Q.cover z).resolve_right (not_or.mpr ⟨nh,w⟩),
      fun x i ↦ r x (Finset.mem_union_right _ i)⟩
  exact large ((overlap M n Q.richL many).subset (fun _ t ↦ t.symm))

include none n in
/-- For frames of one orientation with low contacts, the walls meet
finitely exactly when the normalized lower sides meet finitely. -/
theorem farIffLower (lo : P.LowContacts) (eq : P.b = Q.b) :
    P.Far Q ↔ Set.Finite {x | P.L x ∧ Q.L x} := by
  classical
  refine ⟨fun small ↦ ?_,P.finiteWallOfSmall Q n eq⟩
  by_contra large
  obtain ⟨A,t⟩ := P.lowerTest Q none n eq large
  obtain ⟨B,u⟩ := P.commonContactTest none P.oftenLower
  unfold Far at small
  obtain ⟨z,r,e⟩ := lo (A ∪ B ∪ small.toFinset)
  have wz := t z (fun x i ↦ r x (by simp [i])) (fun x i ↦ e x (by simp [i]))
  have vz := u z (fun x i l _ ↦ r x (by simp [i]) l)
  have a := e z (Finset.mem_union_right _ (small.mem_toFinset.mpr ⟨vz,wz⟩))
  rw [M.L_self] at a
  have := P.blue
  unfold Red at a
  omega

include none in
/-- A sufficiently low point cannot belong to H. Otherwise it sees all
the tested points in L in red and hence belongs to W. -/
theorem excludeHighTest : ∃ E : Finset X, ∀ z,
    (∀ x ∈ E, Red (M.L x z) ∨ M.L x z = 7 - P.b) → ¬ P.H z := by
  obtain ⟨E,t⟩ := P.commonContactTest none P.oftenLower
  refine ⟨E,fun z e h ↦ ?_⟩
  have bp := P.blue
  have w : P.W z := by
    apply t
    intro x i l _
    refine (e x i).resolve_right fun v ↦ ?_
    apply P.cut z x h l
    rw [flip M (show 7-P.b = 3 ∨ 7-P.b = 4 by omega) v]
    omega
  have r := P.fw z w
  rw [P.fh _ h] at r
  unfold Red at r
  omega

include none n in
/-- The classes of a sufficiently low point in frames having a finite
wall intersection are complementary. -/
theorem farLowTest (lo : P.LowContacts) (eq : P.b = Q.b) (far : P.Far Q) :
    ∃ E : Finset X, ∀ z, (∀ x ∈ E, Red (M.L x z) ∨ M.L x z = 7 - P.b) →
      (P.L z ∧ Q.W z) ∨ (P.W z ∧ Q.L z) := by
  classical
  have ll := (P.farIffLower Q none n lo eq).mp far
  unfold Far at far
  obtain ⟨A,u⟩ := P.excludeHighTest none
  obtain ⟨B,v⟩ := Q.excludeHighTest none
  let G := ll.toFinset ∪ far.toFinset
  refine ⟨A ∪ B ∪ G,fun z e ↦ ?_⟩
  have fresh : z ∉ G := by
    intro i
    have t := e _ (Finset.mem_union_right _ i)
    rw [M.L_self] at t
    have := P.blue
    unfold Red at t
    omega
  have a := u z (fun x i ↦ e x (by simp [i]))
  have b := v z (fun x i ↦ by rw [← eq]; exact e x (by simp [i]))
  rcases P.cover z with l|h|w
  · exact .inl ⟨l,((Q.cover z).resolve_left (fun t ↦ fresh
      (Finset.mem_union_left _ (ll.mem_toFinset.mpr ⟨l,t⟩)))).resolve_left b⟩
  · exact (a h).elim
  exact .inr ⟨w,(Q.cover z).resolve_right fun t ↦ fresh
    (Finset.mem_union_right _ (far.mem_toFinset.mpr ⟨w,t.resolve_left b⟩))⟩

include none n in
theorem lowerTransfer (lo : P.LowContacts) (eq : P.b = Q.b) (pq : ¬ P.Far Q)
    (o : R.Often P.L) : ¬ Q.Far R := by
  classical
  have large : Set.Infinite {x | P.L x ∧ Q.L x} :=
    fun fin ↦ pq (P.finiteWallOfSmall Q n eq fin)
  obtain ⟨A,t⟩ := P.lowerTest Q none n eq large
  obtain ⟨B,u⟩ := R.commonContactTest none o
  intro small
  unfold Far at small
  obtain ⟨z,r,e⟩ := lo (A ∪ B ∪ small.toFinset)
  have wz := t z (fun x i ↦ r x (by simp [i])) (fun x i ↦ e x (by simp [i]))
  have vz := u z (fun x i _ ↦ r x (by simp [i]))
  have a := e z (Finset.mem_union_right _ (small.mem_toFinset.mpr ⟨wz,vz⟩))
  rw [M.L_self] at a
  have := P.blue
  unfold Red at a
  omega

include none n in
theorem nearTrans (lo : P.LowContacts) (eq : P.b = Q.b) (er : P.b = R.b)
    (pq : ¬ P.Far Q) (pr : ¬ P.Far R) : ¬ Q.Far R := by
  classical
  obtain ⟨A,t⟩ := P.lowerTest Q none n eq (fun fin ↦ pq (P.finiteWallOfSmall Q n eq fin))
  obtain ⟨B,u⟩ := P.lowerTest R none n er (fun fin ↦ pr (P.finiteWallOfSmall R n er fin))
  intro small
  unfold Far at small
  obtain ⟨z,r,e⟩ := lo (A ∪ B ∪ small.toFinset)
  have wz := t z (fun x i ↦ r x (by simp [i])) (fun x i ↦ e x (by simp [i]))
  have vz := u z (fun x i ↦ r x (by simp [i])) (fun x i ↦ e x (by simp [i]))
  have a := e z (Finset.mem_union_right _ (small.mem_toFinset.mpr ⟨wz,vz⟩))
  rw [M.L_self] at a
  have := P.blue
  unfold Red at a
  omega

/-- Opposite orientations force one more exclusion by a blue triangle. -/
theorem excludeLow (ne : P.b ≠ Q.b) (o : Q.Often P.H) : ¬ P.Often Q.L := by
  classical
  rintro a
  obtain ⟨x,l,u,_⟩ := a ∅
  obtain ⟨y,_,h,b⟩ := o {x}
  obtain ⟨z,_,c⟩ := P.frequent {x,y}
  have bp := P.blue
  have bq := Q.blue
  have xy := (b x (by simp)).trans (Q.fl x u)
  have yz := (c y (by simp)).trans (P.fh y h)
  have xz := (c x (by simp)).trans (P.fl x l)
  have d := step M bq xy (yz.trans (show 7-P.b = Q.b by omega))
    (by rw [xz]; unfold Red; omega)
  exact ne (xz.symm.trans d)

include none n in
private theorem mixedUpper (lo : P.LowContacts) (eq : P.b = Q.b) (ne : P.b ≠ R.b)
    (pq : ¬ P.Far Q) (pr : ¬ P.Far R) (qr : Q.Far R) : P.Often R.H := by
  have a := (R.oftenCover P).resolve_left (fun o ↦ P.lowerTransfer Q R none n lo eq pq o qr)
  have b := a.resolve_right fun w ↦ pr (Far.symm (R.finiteWallOfOften P n w))
  exact ((P.oftenCover R).resolve_left (P.excludeLow R ne b)).resolve_right
    (fun w ↦ pr (P.finiteWallOfOften R n w))

include none n in
private theorem mixedForce (T : Frame M) (lo : P.LowContacts) (eq : P.b = Q.b)
    (ne : P.b ≠ R.b) (pq : ¬ P.Far Q) (pr : ¬ P.Far R) (qr : Q.Far R)
    (pt : P.Far T) (qt : Q.Far T) :
    ∃ F : Finset X, ∀ x, T.L x → (∀ t ∈ F, M.L t x = T.f t) → R.L x := by
  classical
  have rt : ¬ R.Far T := fun t ↦ Q.noFarTriple R T none qr qt t
  have b := P.mixedUpper Q R none n lo eq ne pq pr qr
  have h : ¬ T.Often R.H := fun o ↦ P.commonWallOfOften T none R.richH b o pt
  have w : ¬ T.Often R.W := fun o ↦ rt (Far.symm (T.finiteWallOfOften R n o))
  unfold Often at h w
  push Not at h w
  obtain ⟨A,u⟩ := h
  obtain ⟨B,v⟩ := w
  refine ⟨A ∪ B,fun x l e ↦ (R.cover x).resolve_right ?_⟩
  rintro (r|r)
  · obtain ⟨t,i,d⟩ := u x l r
    exact d (e _ (Finset.mem_union_left _ i))
  obtain ⟨t,i,d⟩ := v x l r
  exact d (e _ (Finset.mem_union_right _ i))

include none n in
/-- A single group of one orientation cannot have contacts with both
groups of the opposite orientation if there are two groups of its own
orientation. This excludes the only mixed five-cycle left by transitivity. -/
theorem noMixedFive (S T : Frame M)
    (lo : P.LowContacts) (lq : Q.LowContacts) (lr : R.LowContacts)
    (eq : P.b = Q.b) (er : R.b = S.b) (ne : P.b ≠ R.b)
    (pq : ¬ P.Far Q) (pt : P.Far T) (qt : Q.Far T)
    (ps : P.Far S) (qr : Q.Far R) (rs : R.Far S) : False := by
  classical
  have pr : ¬ P.Far R := fun t ↦ P.noFarTriple R S none t ps rs
  have qs : ¬ Q.Far S := fun t ↦ Q.noFarTriple R S none qr t rs
  obtain ⟨A,a⟩ := P.mixedForce Q R none n T lo eq ne pq pr qr pt qt
  obtain ⟨B,b⟩ := Q.mixedForce P S none n T lq eq.symm (by rw [←eq,←er]; exact ne)
    (fun t ↦ pq t.symm) qs ps qt pt
  have large : Set.Infinite {x | R.L x ∧ S.L x} := by
    intro fin
    obtain ⟨x,l,e⟩ := T.frequent (A ∪ B ∪ fin.toFinset)
    have rx := a x l (fun t u ↦ e t (by simp [u]))
    have sx := b x l (fun t u ↦ e t (by simp [u]))
    have z := (e x (Finset.mem_union_right _ (fin.mem_toFinset.mpr ⟨rx,sx⟩))).trans (T.fl x l)
    rw [M.L_self] at z
    have := T.blue
    omega
  exact large ((R.farIffLower S none n lr er).mp rs)

include none n in
theorem farSplit (lo : P.LowContacts) (eq : P.b = Q.b) (er : P.b = R.b)
    (qr : Q.Far R) : P.Far Q ↔ ¬ P.Far R :=
  ⟨fun a b ↦ P.noFarTriple Q R none a b qr,fun b ↦
    Classical.byContradiction fun a ↦ P.nearTrans Q R none n lo eq er a b qr⟩

include none n in
private theorem crossAligned (S T : Frame M)
    (lo : P.LowContacts) (lq : Q.LowContacts) (lr : R.LowContacts)
    (eq : P.b = Q.b) (er : R.b = S.b) (ne : P.b ≠ R.b)
    (et : P.b = T.b) (pt : P.Far T) (ps : P.Far S) (qr : Q.Far R)
    (near : ¬ P.Far Q) : ¬ R.Far S := by
  have x : Q.Far T := by
    by_contra z
    exact Q.nearTrans P T none n lq eq.symm (eq.symm.trans et)
      (fun e ↦ near e.symm) z pt
  exact fun rs ↦ P.noMixedFive Q R none n S T lo lq lr eq er ne near pt x ps qr rs

/-- A two-colouring of frames that have low common contacts. -/
def ProperWalls (c : Frame M → Bool) :=
  ∀ P Q, P.LowContacts → Q.LowContacts → P.Far Q → c P ≠ c Q

include none n in
private theorem twoBases (A B C D : Frame M) (la : A.LowContacts) (lc : C.LowContacts)
    (ab : A.Far B) (cd : C.Far D) (eb : A.b = B.b) (ed : C.b = D.b)
    (ne : A.b ≠ C.b)
    (align : ∀ P Q : Frame M, P.LowContacts → Q.LowContacts →
      A.b = P.b → C.b = Q.b → P.Far Q → A.Far C) :
    ∃ c : Frame M → Bool, ProperWalls c := by
  classical
  have other (P : Frame M) (e : A.b ≠ P.b) : C.b = P.b := by
    have := A.blue
    have := C.blue
    have := P.blue
    omega
  let c (P : Frame M) := if A.b = P.b then decide (A.Far P) else decide (¬ C.Far P)
  have cross (P Q : Frame M) (lp : P.LowContacts) (lq : Q.LowContacts)
      (e : A.b = P.b) (f : A.b ≠ Q.b) (r : P.Far Q) : c P ≠ c Q := by
    have u := other Q f
    have ac := align P Q lp lq e u r
    have first : ¬ A.Far P → ¬ C.Far Q := by
      intro a
      exact fun h ↦ A.crossAligned P Q none n C B la lp lq e u.symm f eb ab ac r a h.symm
    have second : ¬ C.Far Q → ¬ A.Far P := by
      intro a
      exact fun h ↦ C.crossAligned Q P none n A D lc lq lp u e.symm
        (fun t ↦ ne (e.trans t.symm)) ed cd ac.symm r.symm a h.symm
    simp only [c,ite_eq_left e,ite_eq_right f,ne_eq,decide_eq_decide]
    tauto
  refine ⟨c,fun P Q lp lq r ↦ ?_⟩
  by_cases e : A.b = P.b
  · by_cases f : A.b = Q.b
    · have := A.farSplit P Q none n la e f r
      simp only [c,ite_eq_left e,ite_eq_left f,ne_eq,decide_eq_decide]
      tauto
    exact cross P Q lp lq e f r
  by_cases f : A.b = Q.b
  · exact (cross Q P lq lp f e r.symm).symm
  have := C.farSplit P Q none n lc (other P e) (other Q f) r
  simp only [c,ite_eq_right e,ite_eq_right f,ne_eq,decide_eq_decide]
  tauto

include none n in
private theorem oneBase (A : Frame M) (la : A.LowContacts)
    (single : ∀ P Q : Frame M, P.LowContacts → Q.LowContacts →
      A.b ≠ P.b → A.b ≠ Q.b → ¬ P.Far Q) : ∃ c : Frame M → Bool, ProperWalls c := by
  classical
  let hit (Q : Frame M) := ∃ T : Frame M, T.LowContacts ∧
    A.b = T.b ∧ ¬ A.Far T ∧ T.Far Q
  let c (P : Frame M) := if A.b = P.b then decide (A.Far P) else decide (hit P)
  have cross (P Q : Frame M) (lp : P.LowContacts)
      (e : A.b = P.b) (f : A.b ≠ Q.b) (r : P.Far Q) : c P ≠ c Q := by
    have h : hit Q ↔ ¬ A.Far P := by
      refine ⟨?_,fun p ↦ ⟨P,lp,e,p,r⟩⟩
      rintro ⟨T,lt,t,a,b⟩ p
      have pt : P.Far T := by
        by_contra z
        exact T.nearTrans A P none n lt t.symm (t.symm.trans e)
          (fun s ↦ a s.symm) (fun s ↦ z s.symm) p
      exact P.noFarTriple T Q none pt r b
    simp only [c,ite_eq_left e,ite_eq_right f,ne_eq,decide_eq_decide]
    rw [h]
    tauto
  refine ⟨c,fun P Q lp lq r ↦ ?_⟩
  by_cases e : A.b = P.b
  · by_cases f : A.b = Q.b
    · have := A.farSplit P Q none n la e f r
      simp only [c,ite_eq_left e,ite_eq_left f,ne_eq,decide_eq_decide]
      tauto
    exact cross P Q lp e f r
  by_cases f : A.b = Q.b
  · exact (cross Q P lq f e r.symm).symm
  exact (single P Q lp lq e f r).elim

include none n in
/-- Colour all frames from returns simultaneously. Two walls with finite
intersection must receive opposite colours, even if their frames are
oriented differently. -/
theorem wallBipartite : ∃ c : Frame M → Bool, ProperWalls c := by
  classical
  by_cases same : ∃ A B : Frame M, A.LowContacts ∧ B.LowContacts ∧
      A.b = B.b ∧ A.Far B
  · obtain ⟨A,B,a,b,e,u⟩ := same
    by_cases second : ∃ C D : Frame M, C.LowContacts ∧ D.LowContacts ∧
        A.b ≠ C.b ∧ A.b ≠ D.b ∧ C.Far D
    · obtain ⟨C,D,i,j,f,g,v⟩ := second
      have k : C.b = D.b := by
        have := A.blue
        have := C.blue
        have := D.blue
        omega
      by_cases cross : ∃ P Q : Frame M, P.LowContacts ∧ Q.LowContacts ∧
          A.b = P.b ∧ C.b = Q.b ∧ P.Far Q
      · obtain ⟨P,Q,p,q,t,y,r⟩ := cross
        have get (Z U V : Frame M) (l : Z.LowContacts) (x : Z.b = U.b)
            (y : U.b = V.b) (d : U.Far V) : ∃ T, Z.Far T ∧ Z.b = T.b := by
          by_cases a : Z.Far U
          · exact ⟨U,a,x⟩
          exact ⟨V,Classical.byContradiction (fun s ↦
            Z.nearTrans U V none n l x (x.trans y) a s d),x.trans y⟩
        obtain ⟨T,h,et⟩ := get P A B p t.symm e u
        obtain ⟨S,w,es⟩ := get Q C D q y.symm k v
        exact twoBases none n P T Q S p q h w et es
          (fun z ↦ f (t.trans (z.trans y.symm))) (fun _ _ _ _ _ _ _ ↦ r)
      exact twoBases none n A B C D a i u v e k f
        (fun P Q p q t y r ↦ (cross ⟨P,Q,p,q,t,y,r⟩).elim)
    exact oneBase none n A a (fun C D i j f g v ↦ second ⟨C,D,i,j,f,g,v⟩)
  refine ⟨fun P ↦ decide (P.b = 3),fun P Q p q f h ↦ ?_⟩
  have a := P.blue
  have b := Q.blue
  simp only [decide_eq_decide] at h
  exact same ⟨P,Q,p,q,by omega,f⟩

include none n in
/-- Any monochromatic finite family of a single orientation has
infinitely many common wall points and infinitely many common lower points. -/
theorem sameColourCommon {c : Frame M → Bool} (proper : ProperWalls c)
    {ι : Type*} [Finite ι] [Nonempty ι] (S : ι → Frame M)
    (lo : ∀ i, (S i).LowContacts)
    (eq : ∀ i j, (S i).b = (S j).b) (same : ∀ i j, c (S i) = c (S j)) :
    Set.Infinite {x | ∀ i, (S i).W x} ∧ Set.Infinite {x | ∀ i, (S i).L x} :=
  commonIntersections none S n eq (fun i j fin ↦ proper _ _ (lo i) (lo j) fin (same i j))

include none n in
/-- In the presence of a fixed far pair, a single finite test makes the
lower and wall classes of the entire finite family agree up to swapping. -/
theorem lowFamilyTest {ι : Type*} [Finite ι] (S : ι → Frame M)
    (lo : P.LowContacts) (lq : Q.LowContacts) (pq : P.Far Q) (eq : P.b = Q.b)
    (same : ∀ i, P.b = (S i).b) (allLow : ∀ i, (S i).LowContacts) :
    ∃ E : Finset X, ∀ x, (∀ t ∈ E, Red (M.L t x) ∨ M.L t x = 7-P.b) →
      (P.L x ∧ Q.W x ∨ P.W x ∧ Q.L x) ∧
      ∀ i, (P.Far (S i) → ((S i).L x ∧ Q.L x) ∨ ((S i).W x ∧ Q.W x)) ∧
        (¬ P.Far (S i) → ((S i).L x ∧ P.L x) ∨ ((S i).W x ∧ P.W x)) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨A,u⟩ := P.farLowTest Q none n lo eq pq
  have pick (i) : ∃ E : Finset X, ∀ x,
      (∀ t ∈ E, Red (M.L t x) ∨ M.L t x = 7-P.b) →
      ((S i).L x ∧ (if P.Far (S i) then Q.L x else P.L x)) ∨
      ((S i).W x ∧ (if P.Far (S i) then Q.W x else P.W x)) := by
    by_cases f : P.Far (S i)
    · obtain ⟨E,v⟩ := P.farLowTest (S i) none n lo (same i) f
      refine ⟨A ∪ E,fun x e ↦ ?_⟩
      have a := u x (fun t i ↦ e t (Finset.mem_union_left _ i))
      have b := v x (fun t i ↦ e t (Finset.mem_union_right _ i))
      simp only [ite_eq_left f]
      have z : ¬ (P.L x ∧ P.W x) := by
        rintro ⟨l,w⟩
        have r := P.fw x w
        rw [P.fl _ l] at r
        unfold Red at r
        have := P.blue
        omega
      tauto
    have g : Q.Far (S i) := by
      by_contra h
      exact (S i).nearTrans P Q none n (allLow i) (same i).symm
        ((same i).symm.trans eq) (fun a ↦ f a.symm) (fun a ↦ h a.symm) pq
    obtain ⟨E,v⟩ := Q.farLowTest (S i) none n lq (eq.symm.trans (same i)) g
    refine ⟨A ∪ E,fun x e ↦ ?_⟩
    have a := u x (fun t i ↦ e t (Finset.mem_union_left _ i))
    have b := v x (fun t i ↦ by rw [←eq]; exact e t (Finset.mem_union_right _ i))
    simp only [ite_eq_right f]
    have z : ¬ (Q.L x ∧ Q.W x) := by
      rintro ⟨l,w⟩
      have r := Q.fw x w
      rw [Q.fl _ l] at r
      unfold Red at r
      have := Q.blue
      omega
    tauto
  choose E test using pick
  refine ⟨A ∪ Finset.univ.biUnion E,fun x e ↦ ⟨u x (fun t i ↦
    e t (Finset.mem_union_left _ i)),fun i ↦ ?_⟩⟩
  have c := test i x (fun t j ↦ e t (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,j⟩)))
  by_cases f : P.Far (S i)
  · simp only [ite_eq_left f] at c
    exact ⟨fun _ ↦ c,fun d ↦ (d f).elim⟩
  simp only [ite_eq_right f] at c
  exact ⟨fun d ↦ (f d).elim,fun _ ↦ c⟩

include none n in
/-- With a far pair present, a red edge simultaneously crosses from L to
W in every frame, with both endpoints arbitrarily low. -/
theorem lowCrossing {ι : Type*} [Finite ι] (S : ι → Frame M)
    (lo : P.LowContacts) (lq : Q.LowContacts) (pq : P.Far Q) (eq : P.b = Q.b)
    (same : ∀ i, P.b = (S i).b) (allLow : ∀ i, (S i).LowContacts) (F : Finset X) :
    ∃ x y, Red (M.L x y) ∧
      (∀ t ∈ F, Red (M.L t x) ∨ M.L t x = 7-P.b) ∧
      (∀ t ∈ F, Red (M.L t y) ∨ M.L t y = 7-P.b) ∧
      ∀ i, (S i).L x ∧ (S i).W y ∨ (S i).W x ∧ (S i).L y := by
  classical
  obtain ⟨E,test⟩ := P.lowFamilyTest Q none n S lo lq pq eq same allLow
  have blue : 7-P.b = 3 ∨ 7-P.b = 4 := by have := P.blue; omega
  obtain ⟨z,_,_⟩ := P.frequent ∅
  obtain ⟨x,_,e⟩ := extreme M (.inl rfl) blue z (E ∪ F)
  obtain ⟨cx,sx⟩ := test x (fun t h ↦ e t (Finset.mem_union_left _ h))
  have exclusive (V : Frame M) (v : X) : ¬ (V.L v ∧ V.W v) := by
    rintro ⟨l,w⟩
    have r := V.fw v w
    rw [V.fl _ l] at r
    unfold Red at r
    have := V.blue
    omega
  have pick : ∃ a, Red a ∧ ∀ y, M.L x y = a →
      ¬ (P.L x ∧ P.L y) ∧ ¬ (P.W x ∧ P.W y) := by
    have := exclusive P x
    rcases cx with ⟨l,_⟩|⟨w,_⟩
    · obtain ⟨a,r,m⟩ := P.low x l
      exact ⟨a,r,fun y h ↦ ⟨fun g ↦ m y g.2 h,fun g ↦ this ⟨l,g.1⟩⟩⟩
    obtain ⟨a,r,m⟩ := P.wall x w
    exact ⟨a,r,fun y h ↦ ⟨fun g ↦ this ⟨g.1,w⟩,fun g ↦ m y g.2 h⟩⟩
  obtain ⟨a,r,m⟩ := pick
  obtain ⟨y,d,u⟩ := extreme M r blue x (E ∪ F)
  obtain ⟨cy,sy⟩ := test y (fun t h ↦ u t (Finset.mem_union_left _ h))
  have diff := m y d
  refine ⟨x,y,d.symm ▸ r,fun t h ↦ e t (Finset.mem_union_right _ h),
    fun t h ↦ u t (Finset.mem_union_right _ h),fun i ↦ ?_⟩
  by_cases f : P.Far (S i)
  · have t := (sx i).1 f
    have v := (sy i).1 f
    have ex := exclusive Q x
    have ey := exclusive Q y
    clear sx sy
    tauto
  have t := (sx i).2 f
  have v := (sy i).2 f
  clear sx sy
  tauto

end RACatalog.S0N2.RA79.Frame
