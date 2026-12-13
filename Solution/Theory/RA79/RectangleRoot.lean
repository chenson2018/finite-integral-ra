/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.RectangleEnds

/-!
# Two-sided gaps from a rectangle of final segments

Each vertex in the second rectangle has blue predecessors below any
prescribed opposite vertex, and a blue successor above the entire
opposite part. If a single interval cannot enclose that part, there
is an infinite descending alternation of red and blue contacts.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.RectangleRoot
open Deletion IntervalContacts RectangleEnds

variable {X : Type*} {M : code.Rep X} {b d : ℕ} {p t u a x y w : X}

/-- A blue successor in the opposite order of some point past t. -/
def Reach (M : code.Rep X) (p t : X) (d b : ℕ) (x : X) : Prop :=
  M.L p x = 3 - d ∧ ∃ a, M.L p a = d ∧ M.L t a = b ∧ M.L a x = b

/-- A blue interval in the signed order encloses the whole set S
and the outside point y, which is red to every member of S. -/
def Enclosed (M : code.Rep X) (p y : X) (d b : ℕ) (S : Set X) : Prop :=
  ∃ q z, M.L p q = d ∧ M.L p z = d ∧ M.L q y = b ∧ M.L y z = b ∧
    ∀ x ∈ S, M.L q x = b ∧ M.L x z = b ∧ Red (M.L y x)

/-- Down a single signed order the contacts alternate forever.
All blue contacts are predecessors of the same outside point. -/
def Alternates (M : code.Rep X) (p y : X) (d b : ℕ) (S : Set X) : Prop :=
  ∃ x q : ℕ → X, (∀ i, x i ∈ S ∧ M.L p (x i) = d ∧ Red (M.L y (x i)) ∧
    M.L p (q i) = d ∧ M.L (q i) y = b ∧ M.L (q i) (x i) = b ∧
    ∃ a, M.L p a = 3 - d ∧ M.L (q i) a = b ∧ M.L y a = b ∧ M.L a (x i) = b) ∧
    ∀ i j, i < j → M.L (x j) (q i) = b

variable (k : Blue b) (r : Red d)
include k r

theorem infiniteReach (pt : M.L p t = d) :
    Set.Infinite {x | Reach M p t d b x} := by
  apply (successors k r pt ∅).mono
  rintro x ⟨px,a,pa,ta,_,ax⟩
  exact ⟨px,a,pa,ta,ax⟩

private theorem directed (py : M.L p y = d) (px : M.L p x = 3 - d)
    (n : ¬ Red (M.L y x)) (no : M.L y x ≠ b) : M.L x y = b := by
  have ne : y ≠ x := by intro e; rw [e,px] at py; unfold Red at r; omega
  have nz := mt (M.eq_zero_iff _ _).mp ne
  have lt : M.L y x < 5 := M.lt _ _
  exact (flip M (br k) (show M.L y x = 7 - b by unfold Blue Red at *; omega)).trans (bd k)

variable (pt : M.L p t = d) (pu : M.L p u = 3 - d)
    (rect : ∀ a w, M.L p a = d → M.L t a = b → M.L p w = 3 - d → M.L u w = b →
      M.L a w = d)
include pt pu rect

/-- A common blue contact of y and the generator a of x has to
precede both. In particular it precedes x in the opposite order. -/
theorem lower (hy : Reach M p u (3 - d) b y) (hx : Reach M p t d b x) :
    ∃ q, M.L p q = 3 - d ∧ M.L q y = b ∧ M.L q x = b ∧
      ∃ a, M.L p a = 3 - (3 - d) ∧ M.L q a = b ∧ M.L y a = b ∧ M.L a x = b := by
  obtain ⟨py,w,pw,uw,wy⟩ := hy
  rw [rd r] at py
  obtain ⟨px,a,pa,ta,ax⟩ := hx
  have ya := (square k r pt pu rect pa ta pw uw px ax py wy).2.1
  have ne : y ≠ a := by intro e; rw [e,M.L_self] at ya; unfold Blue at k; omega
  obtain ⟨q,pq,yq,aq⟩ := sharedBlue (rr r) (py.trans (rd r).symm) (pa.trans (rd r).symm) ne
  have qa := directed k r pa pq aq (fun e ↦
    yq ((square k r pt pu rect pa ta pw uw pq e py wy).2.2.symm ▸ r))
  have qy := directed k r py pq yq (by
    intro e
    have wq := step M k wy e (comparable M (rr r) pw pq)
    have uq := step M k uw wq (comparable M (rr r) pu pq)
    exact aq ((rect _ _ pa ta pq uq).symm ▸ r))
  exact ⟨q,pq,qy,step M k qa ax (comparable M (rr r) pq px),
    a,pa.trans (rd r).symm,qa,ya,ax⟩

/-- Above y there is a point of the original final segment, hence
a common strict upper bound for the whole opposite part. -/
theorem upper (hy : Reach M p u (3 - d) b y) :
    ∃ z, M.L p z = 3 - d ∧ M.L y z = b ∧
      ∀ x, Reach M p t d b x → M.L x z = b ∧ M.L y x = d := by
  obtain ⟨py,w,pw,uw,wy⟩ := hy
  obtain ⟨z,pz,yz⟩ := bracket M (rr r) k (oppositeOutside (rr r) py).1
  rw [rd r] at py
  have wz := step M k wy yz (comparable M (rr r) pw pz)
  refine ⟨z,pz,yz,?_⟩
  rintro x ⟨px,a,pa,ta,ax⟩
  obtain ⟨xw,_,yx⟩ := square k r pt pu rect pa ta pw uw px ax py wy
  exact ⟨step M k xw wz (comparable M (rr r) px pz),yx⟩

omit pt pu rect in
private theorem least (F : Finset X) (h : F.Nonempty) (sub : ∀ x ∈ F, M.L p x = d) :
    ∃ x ∈ F, ∀ z ∈ F, x = z ∨ M.L x z = b := by
  classical
  induction F using Finset.induction_on with
  | empty => simp at h
  | @insert y F out ih =>
    have py := sub y (by simp)
    by_cases e : F.Nonempty
    · obtain ⟨x,fx,low⟩ := ih e (fun z f ↦ sub _ (Finset.mem_insert_of_mem f))
      have px := sub x (by simp [fx])
      by_cases yx : M.L y x = b
      · refine ⟨y,by simp,?_⟩
        intro z f
        rcases Finset.mem_insert.mp f with rfl|g
        · exact .inl rfl
        right
        rcases low z g with rfl|xz
        · exact yx
        exact step M k yx xz (comparable M r py (sub z f))
      have ne : y ≠ x := by intro a; exact out (a.symm ▸ fx)
      have nz := mt (M.eq_zero_iff _ _).mp ne
      have lt : M.L y x < 5 := M.lt _ _
      have nr := comparable M r py px
      have xy := (flip M (br k) (show M.L y x = 7 - b by unfold Blue Red at *; omega)).trans (bd k)
      exact ⟨x,by simp [fx],fun z f ↦ (Finset.mem_insert.mp f).elim
        (fun eq ↦ .inr (eq.symm ▸ xy)) (low z)⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp e]
    exact ⟨y,by simp,by simp⟩

/-- Each finite selection from the opposite side lies inside one
blue interval witnessing the gap at y. -/
theorem finiteIntervals (hy : Reach M p u (3 - d) b y)
    (F : Finset X) (sub : ∀ x ∈ F, Reach M p t d b x) :
    Enclosed M p y (3 - d) b (↑F : Set X) := by
  classical
  obtain ⟨z,pz,yz,top⟩ := upper k r pt pu rect hy
  obtain ⟨s,hs⟩ := (infiniteReach k r pt).nonempty
  have all (x) (f : x ∈ insert s F) : Reach M p t d b x :=
    (Finset.mem_insert.mp f).elim (fun eq ↦ eq.symm ▸ hs) (sub x)
  obtain ⟨x,fx,low⟩ := least (p := p) k (rr r) (insert s F)
    (Finset.insert_nonempty _ _) (fun j e ↦ (all j e).1)
  obtain ⟨q,pq,qy,qx,_⟩ := lower k r pt pu rect hy (all x fx)
  refine ⟨q,z,pq,pz,qy,yz,fun i f ↦ ⟨?_,(top i (sub i f)).1,(top i (sub i f)).2.symm ▸ r⟩⟩
  rcases low i (Finset.mem_insert_of_mem f) with rfl|xi
  · exact qx
  exact step M k qx xi (comparable M (rr r) pq (sub i f).1)

/-- Failure of a common lower bound forces an infinite descending
chain with alternating blue and red contacts to the given y. -/
theorem intervalOrAlternation (hy : Reach M p u (3 - d) b y) :
    Enclosed M p y (3 - d) b {x | Reach M p t d b x} ∨
    Alternates M p y (3 - d) b {x | Reach M p t d b x} := by
  classical
  obtain ⟨z,pz,yz,top⟩ := upper k r pt pu rect hy
  by_cases e : Enclosed M p y (3 - d) b {x | Reach M p t d b x}
  · exact .inl e
  right
  have earlier (q) (pq : M.L p q = 3 - d) (qy : M.L q y = b) :
      ∃ x, Reach M p t d b x ∧ M.L x q = b := by
    by_contra! h
    apply e
    refine ⟨q,z,pq,pz,qy,yz,fun i f ↦ ⟨?_,(top i f).1,(top i f).2.symm ▸ r⟩⟩
    have ne : i ≠ q := by
      intro eq
      have iy := (rev r (top i f).2)
      rw [eq,qy] at iy
      exact rb (rr r) k iy.symm
    have nz := mt (M.eq_zero_iff _ _).mp ne
    have lt : M.L i q < 5 := M.lt _ _
    have nr := comparable M (rr r) f.1 pq
    have miss := h i f
    exact (flip M (br k) (show M.L i q = 7 - b by unfold Blue Red at *; omega)).trans (bd k)
  let good (v : X × X) := Reach M p t d b v.1 ∧ M.L p v.2 = 3 - d ∧
    M.L v.2 y = b ∧ M.L v.2 v.1 = b ∧
    ∃ a, M.L p a = 3 - (3 - d) ∧ M.L v.2 a = b ∧ M.L y a = b ∧ M.L a v.1 = b
  let rel (v v' : X × X) := M.L v'.1 v.2 = b
  have more (G : Finset (X × X)) (old : ∀ i ∈ G, good i) :
      ∃ v, good v ∧ ∀ i ∈ G, rel i v := by
    have next : ∃ x, Reach M p t d b x ∧ ∀ i ∈ G, M.L x i.2 = b := by
      by_cases non : G.Nonempty
      · have get (q) (f : q ∈ G.image Prod.snd) : M.L p q = 3 - d ∧ M.L q y = b := by
          obtain ⟨i,gi,rfl⟩ := Finset.mem_image.mp f
          exact ⟨(old i gi).2.1,(old i gi).2.2.1⟩
        obtain ⟨q,gq,low⟩ := least (p := p) k (rr r) (G.image Prod.snd)
          (non.image _) (fun i f ↦ (get i f).1)
        obtain ⟨x,hx,xq⟩ := earlier q (get q gq).1 (get q gq).2
        refine ⟨x,hx,fun i gi ↦ ?_⟩
        rcases low _ (Finset.mem_image_of_mem Prod.snd gi) with eq|qi
        · exact eq ▸ xq
        exact step M k xq qi (comparable M (rr r) hx.1 (old i gi).2.1)
      obtain ⟨x,hx⟩ := (infiniteReach k r pt).nonempty
      exact ⟨x,hx,fun i f ↦ (non ⟨i,f⟩).elim⟩
    obtain ⟨x,hx,more⟩ := next
    obtain ⟨q,pq,qy,qx⟩ := lower k r pt pu rect hy hx
    exact ⟨(x,q),⟨hx,pq,qy,qx⟩,more⟩
  obtain ⟨v,h,s⟩ := exists_seq_of_forall_finset_exists good rel more
  exact ⟨fun i ↦ (v i).1,fun i ↦ (v i).2,fun i ↦
    ⟨(h i).1,(h i).1.1,(top _ (h i).1).2.symm ▸ r,(h i).2⟩,s⟩

/-- The second rectangle has interval gaps in both orders. Even when
the two parts are infinite, every row and column without infinite
alternation admits a single pair of endpoints for the entire other part. -/
theorem doubleIntervals :
    ∃ Y Z : Set X, Y.Infinite ∧ Z.Infinite ∧
      (∀ y ∈ Y, M.L p y = d) ∧ (∀ x ∈ Z, M.L p x = 3 - d) ∧
      (∀ y ∈ Y, ∀ x ∈ Z, M.L y x = d) ∧
      (∀ y ∈ Y, (∀ F : Finset X, ↑F ⊆ Z → Enclosed M p y (3 - d) b ↑F) ∧
        (Enclosed M p y (3 - d) b Z ∨ Alternates M p y (3 - d) b Z)) ∧
      (∀ x ∈ Z, (∀ F : Finset X, ↑F ⊆ Y → Enclosed M p x d b ↑F) ∧
        (Enclosed M p x d b Y ∨ Alternates M p x d b Y)) := by
  have swap : ∀ w a, M.L p w = 3 - d → M.L u w = b → M.L p a = 3 - (3 - d) →
      M.L t a = b → M.L w a = 3 - d :=
    fun w a pw uw pa ta ↦ rev r (rect _ _ (pa.trans (rd r)) ta pw uw)
  refine ⟨_,_,infiniteReach k (rr r) pu,infiniteReach k r pt,
    fun _ h ↦ h.1.trans (rd r),fun _ h ↦ h.1,?_,?_,?_⟩
  · intro y hy x hx
    obtain ⟨_,_,_,get⟩ := upper k r pt pu rect hy
    exact (get x hx).2
  · intro y hy
    exact ⟨fun F sub ↦ finiteIntervals k r pt pu rect hy F (fun _ e ↦ sub e),
      intervalOrAlternation k r pt pu rect hy⟩
  intro x hx
  have h : Reach M p t (3 - (3 - d)) b x := by rw [rd r]; exact hx
  have s := intervalOrAlternation k (rr r) pu (pt.trans (rd r).symm) swap h
  rw [rd r] at s
  refine ⟨fun F sub ↦ ?_,s⟩
  have f := finiteIntervals k (rr r) pu (pt.trans (rd r).symm) swap h F (fun _ e ↦ sub e)
  rwa [rd r] at f

/-- Both alternatives involve only signed neighbours of p and the
blue direction of the original rectangle. -/
def Table (M : code.Rep X) (p : X) (d b : ℕ) : Prop :=
  ∃ q a : ℕ → X, BlueChain M q ∧ BlueChain M a ∧
    (∀ i, M.L p (q i) = d ∧ M.L p (a i) = 3 - d ∧ M.L (q i) (a i) = b) ∧
    ((∀ i j, i ≠ j → M.L (q i) (a j) = d) ∨
      HalfGraph M (fun i ↦ q (2*i)) (fun i ↦ a (2*i+1)) d b)

omit pt pu rect in
/-- An alternation yields a half-graph or an infinite blue matching
with every off-diagonal entry red. Both parts are in the original
signed neighbourhoods. -/
theorem Alternates.table {S : Set X} (h : Alternates M p y d b S) :
    Table M p d b := by
  classical
  obtain ⟨x,q,mem,lt⟩ := h
  choose a pa qa ya ax using fun i ↦ (mem i).2.2.2.2.2.2
  have pq i := (mem i).2.2.2.1
  have qy i := (mem i).2.2.2.2.1
  have red (i j) (ij : i < j) : M.L (q i) (a j) = d :=
    (cyc r (pq i) ((pa j).symm ▸ rr r) (diagonal M k (qy i) (ya j) (ax j) (lt i j ij))).2
  have desc (i j) (ij : i < j) : M.L (q i) (q j) = 7 - b :=
    flip M k (step M k (mem j).2.2.2.2.2.1 (lt i j ij) (comparable M r (pq j) (pq i)))
  let lab (u v : X) : Fin 5 := ⟨M.L u v,M.lt _ _⟩
  obtain ⟨g,⟨c,e⟩,mono,same⟩ := thin fun i j ↦ (lab (a i) (a j),lab (q j) (a i))
  have aa (i j) (ij : i < j) : M.L (a (g i)) (a (g j)) = c.val :=
    congrArg (fun z ↦ z.1.val) (same i j ij)
  have late (i j) (ij : i < j) : M.L (q (g j)) (a (g i)) = e.val :=
    congrArg (fun z ↦ z.2.val) (same i j ij)
  have bc : Blue c.val := by
    have n := comparable M (rr r) (pa (g 0)) (pa (g 1))
    have ne : a (g 0) ≠ a (g 1) := by
      intro eq
      have h := qa (g 0)
      rw [eq] at h
      exact rb r k ((red _ _ (mono (show 0 < 1 by decide))).symm.trans h)
    have nz := mt (M.eq_zero_iff _ _).mp ne
    rw [aa 0 1 (by decide)] at nz n
    unfold Blue Red at *
    omega
  refine ⟨q ∘ g,a ∘ g,⟨_,br k,fun i j ij ↦ desc _ _ (mono ij)⟩,⟨_,bc,aa⟩,
    fun i ↦ ⟨pq _,pa _,qa _⟩,?_⟩
  by_cases re : Red e.val
  · left
    intro i j ne
    rcases lt_or_gt_of_ne ne with ij|ji
    · exact red _ _ (mono ij)
    exact (cyc r (pq (g i)) ((pa (g j)).symm ▸ rr r)
      ((late j i ji).symm ▸ re)).2
  have blue (i j) (ij : i < j) : M.L (q (g j)) (a (g i)) = b :=
    step M k (qy _) (ya _) (fun h ↦ re ((late i j ij) ▸ h))
  exact .inr ⟨⟨_,br k,fun i j ij ↦ desc _ _ (mono (by omega : 2*i < 2*j))⟩,
    ⟨_,bc,fun i j ij ↦ aa _ _ (by omega : 2*i+1 < 2*j+1)⟩,r,k,
    fun i j ij ↦ red _ _ (mono (by omega : 2*i < 2*j+1)),
    fun i j ji ↦ blue _ _ (by omega : 2*j+1 < 2*i)⟩

/-- Either a half-graph or a matching occurs in the signed orders,
or two infinite sets give simultaneous gaps. In the latter case every
point on either side has one interval enclosing the entire other set. -/
theorem tableOrEnclosed :
    Table M p d b ∨ Table M p (3 - d) b ∨
    ∃ Y Z : Set X, Y.Infinite ∧ Z.Infinite ∧
      (∀ y ∈ Y, M.L p y = d ∧ Enclosed M p y (3 - d) b Z) ∧
      (∀ x ∈ Z, M.L p x = 3 - d ∧ Enclosed M p x d b Y) ∧
      ∀ y ∈ Y, ∀ x ∈ Z, M.L y x = d := by
  refine or_iff_not_imp_left.mpr fun n ↦ or_iff_not_imp_left.mpr fun m ↦ ?_
  obtain ⟨Y,Z,iy,iz,sy,sz,cross,row,col⟩ := doubleIntervals k r pt pu rect
  exact ⟨Y,Z,iy,iz,fun y h ↦ ⟨sy y h,(row y h).2.resolve_right
      (fun a ↦ m (a.table k (rr r)))⟩,
    fun x h ↦ ⟨sz x h,(col x h).2.resolve_right (fun a ↦ n (a.table k r))⟩,cross⟩

end RACatalog.S0N2.RA79.RectangleRoot
