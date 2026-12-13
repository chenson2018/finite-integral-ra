/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.GapRoot

/-!
# Reversed arrows at a root with convex blue contacts

A return between the two extreme neighbours sees every tested edge of the
opposite family. Some two-step path from the root to the middle, in one
of the red directions, passes through that opposite family. Otherwise
two successive middles would be red to one another and complete the same
edge. The new intermediate vertices approach the boundary of their family.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IntervalEdge
open Deletion IntervalContacts

variable {X : Type*} {M : code.Rep X} {x p q a z w u v : X} {b d : ℕ}

private structure Crossing (M : code.Rep X) (x : X) (d b : ℕ)
    (F : Finset X) (a z w : X) : Prop where
  low : Extreme M F (7 - b) a
  high : Extreme M F b z
  first : M.L x a = d
  last : M.L x z = 3 - d
  start : M.L z w = b
  stop : M.L w a = b
  edge : Red (M.L z a)
  left : Tail M x (3 - d) a b
  right : Tail M x d z (7 - b)

variable {F : Finset X}

private theorem crossing (f : Flat M x) (r : Red d) (k : Blue b) (F : Finset X) :
    ∃ a z w, Crossing M x d b F a z w := by
  obtain ⟨y,xy,t⟩ := hasEnd f r (br k)
  obtain ⟨z,a,l,m,h,g,n,s,e⟩ := farPair f r (br k) xy t F
  rw [bd k] at h s
  obtain ⟨w,i,j⟩ := middle M k e
  exact ⟨a,z,w,g,h,m,l,i,j,e,s,n⟩

private theorem Crossing.turn (r : Red d) (k : Blue b) (h : Crossing M x d b F a z w) :
    Crossing M x (3 - d) (7 - b) F z a w := by
  refine ⟨?_,h.low,h.last,h.first.trans (rd r).symm,flip M k h.stop,flip M k h.start,
    reverseRed M h.edge,?_,?_⟩
  · rw [bd k]; exact h.high
  · rw [rd r]; exact h.right
  · rw [bd k]; exact h.left

private theorem Crossing.below (f : Flat M x) (r : Red d) (k : Blue b)
    (h : Crossing M x d b F a z w) (i : M.L x u = d)
    (t : Tail M x (3 - d) u (7 - b)) : M.L a u = b := by
  have no := sameEnd f r (br k) h.last i h.right t
  have ne : a ≠ u := fun e ↦ no (e ▸ h.edge)
  have nz := mt (M.eq_zero_iff _ _).mp ne
  have l : M.L a u < 5 := M.lt _ _
  have m := comparable M r h.first i
  have s : M.L a u ≠ 7 - b := fun e ↦ no (outward f r (br k) h.last h.right h.first h.edge i e)
  unfold Red Blue at *
  omega

private theorem Crossing.hit (f : Flat M x) (r : Red d) (k : Blue b)
    (h : Crossing M x d b F a z w) (i : M.L x u = d)
    (t : Tail M x (3 - d) u (7 - b)) (j : M.L u z = b) : Red (M.L u w) :=
  diagonal M k j h.start h.stop (h.below f r k i t)

private theorem Crossing.near (f : Flat M x) (r : Red d) (k : Blue b)
    (h : Crossing M x d b F a z w) (i : M.L x u = d)
    (t : Tail M x (3 - d) u (7 - b)) (m : u ∈ F) : Red (M.L u w) :=
  h.hit f r k i t ((h.high _ m).resolve_left
    (fun e ↦ sameEnd f r (br k) h.last i h.right t (reverseRed M e)))

private theorem Crossing.page (f : Flat M x) (r : Red d) (k : Blue b)
    (h : Crossing M x d b F a z w) (e : Family M x d (7 - b) (p, q))
    (i : p ∈ F) (j : q ∈ F) : M.L w p = d ∧ M.L q w = d := by
  obtain ⟨l,m,n,t⟩ := e
  rw [bd k] at t
  have u := h.near f r k l (otherEnd f r k m l n t) i
  have v := (h.turn r k).near f (rr r) (br k) m (by rw [rd r,bd k]; exact t) j
  have g := cyc r (cyc r l (m.symm ▸ rr r) (reverseRed M n)).2 u v
  exact ⟨(rev (rr r) g.1).trans (rd r),g.2⟩

private theorem Crossing.blue (f : Flat M x) (r : Red d) (k : Blue b)
    (h : Crossing M x d b F a z w) (e : Family M x d (7 - b) (p, q))
    (i : p ∈ F) (j : q ∈ F) : Blue (M.L x w) := by
  have no := sameRed M (e.1.symm ▸ r) (e.1.trans (h.page f r k e i j).1.symm)
  have ne : x ≠ w := by
    rintro rfl
    exact rb r k (h.first.symm.trans h.stop)
  have nz := mt (M.eq_zero_iff _ _).mp ne
  have l : M.L x w < 5 := M.lt _ _
  unfold Red Blue at *
  omega

private def Exit (M : code.Rep X) (x w : X) (d b : ℕ) :=
  ∃ u, M.L x u = d ∧ M.L u w = d ∧ Tail M x (3 - d) u (7 - b)

private theorem noExit (f : Flat M x) (r : Red d) (k : Blue b)
    (g : Blue (M.L x w)) (n : ¬ Exit M x w d b) :
    ∃ t, ∀ F : Finset X, w ∈ F → t ∈ F → ∀ a z v, Crossing M x d b F a z v →
      M.L w z = b := by
  have ne : x ≠ w := by rintro rfl; rw [M.L_self] at g; unfold Blue at g; omega
  obtain ⟨u,i,j⟩ := redPath M r ne (fun e ↦ rb r g e.symm)
  obtain ⟨c,h,s⟩ := someTail (rr r) (oppositeOutside (rr r) (i.trans (rd r).symm))
    (f (rr r) (i.trans (rd r).symm))
  have cb : c = b := by
    by_contra no
    exact n ⟨u,i,j,(show c = 7 - b by unfold Blue at *; omega) ▸ s⟩
  subst c
  obtain ⟨t,l,m⟩ := s
  refine ⟨t,fun F i' j' a z v h ↦ (h.high w i').resolve_left ?_⟩
  have uz := m z h.last ((h.high t j').resolve_left (comparable M (rr r) l h.last))
  exact comparable M r j (cyc r i (h.last.symm ▸ rr r) uz).2

private def Frequent (M : code.Rep X) (x : X) (d b : ℕ) :=
  ∀ F : Finset X, ∃ a z w, Crossing M x d b F a z w ∧ Exit M x w d b

private theorem frequent (f : Flat M x) (r : Red d) (k : Blue b)
    (e : Family M x d (7 - b) (p, q)) : Frequent M x d b ∨ Frequent M x (3 - d) (7 - b) := by
  classical
  by_contra! no
  unfold Frequent at no
  push Not at no
  obtain ⟨⟨F,u⟩,⟨G,v⟩⟩ := no
  let H := insert p (insert q (F ∪ G))
  obtain ⟨a,z,w,h⟩ := crossing f r k H
  have hp : p ∈ H := by simp [H]
  have hq : q ∈ H := by simp [H]
  have g := h.blue f r k e hp hq
  have proj (J : Finset X) (s : J ⊆ H) : Crossing M x d b J a z w :=
    { h with
      low := fun y m ↦ h.low _ (s m)
      high := fun y m ↦ h.high _ (s m) }
  obtain ⟨t,j⟩ := noExit f r k g (u a z w (proj F (by
    intro y m; simp [H,m])))
  obtain ⟨l,m⟩ := noExit f (rr r) (br k) g (v z a w ((proj G (by
    intro y m; simp [H,m])).turn r k))
  let I := insert w (insert t (insert l H))
  obtain ⟨a',z',w',h'⟩ := crossing f r k I
  have wz := j I (by simp [I]) (by simp [I]) _ _ _ h'
  have wa := m I (by simp [I]) (by simp [I]) _ _ _ (h'.turn r k)
  have i := (h.page f r k e hp hq).1
  have i' := (h'.page f r k e (by simp [I,hp]) (by simp [I,hq])).1
  exact sameRed M (i.symm ▸ r) (i.trans i'.symm)
    (diagonal M k wz h'.start h'.stop ((flip M (br k) wa).trans (bd k)))

private theorem closer (f : Flat M x) (r : Red d) (k : Blue b)
    (e : Family M x d (7 - b) (p, q)) (i : M.L x u = d)
    (j : M.L u w = d) (l : M.L q w = d) : M.L u p = b := by
  have no := sameRed M (l.symm ▸ r) (l.trans j.symm)
  have ne : u ≠ p := fun g ↦ no (g.symm ▸ e.2.2.1)
  have nz := mt (M.eq_zero_iff _ _).mp ne
  have lim : M.L u p < 5 := M.lt _ _
  have m : ¬ Red (M.L u p) := comparable M r i e.1
  have t := e.2.2.2
  rw [bd k] at t
  have s : M.L u p ≠ 7 - b := fun g ↦ no (outward f r k e.2.1 t e.1 e.2.2.1 i
    ((flip M (br k) g).trans (bd k)))
  unfold Red Blue at *
  omega

private structure Row (M : code.Rep X) (x p : X) (d b : ℕ) (u v w : X) : Prop where
  fam : Family M x d (7 - b) (u,v)
  diag : M.L u w = d
  base : M.L v w = b
  anchor : M.L w p = d
  blue : Blue (M.L x w)
  bound : M.L u p = b
  meet : ∀ t, M.L x t = d → Tail M x (3 - d) t (7 - b) → M.L t p = b → Red (M.L t w)
  before : ∀ t, M.L x t = d → Tail M x (3 - d) t (7 - b) →
    ¬ Red (M.L v t) → M.L v t = b

private theorem addRow (f : Flat M x) (r : Red d) (k : Blue b)
    (e : Family M x d (7 - b) (p, q)) (o : Frequent M x d b) (F : Finset X) :
    ∃ u v w, Row M x p d b u v w ∧ Extreme M F (7 - b) v ∧
      ∀ l m, l ∈ F → m ∈ F → Family M x d (7 - b) (l,m) → M.L w l = d ∧ M.L m w = d := by
  classical
  let G := insert p (insert q F)
  obtain ⟨a,z,w,h,u,i,j,t⟩ := o G
  have hp : p ∈ G := by simp [G]
  have hq : q ∈ G := by simp [G]
  obtain ⟨wp,qw⟩ := h.page f r k e hp hq
  obtain ⟨v,l,g,n⟩ := farContact (rr r) (br k) t (insert a (insert w F))
  have m := otherEnd f (rr r) (br k) (i.trans (rd r).symm) l n t
  rw [rd r] at m
  have low (y) (mem : y ∈ insert a (insert w F)) (no : ¬ Red (M.L y v)) :=
    (flip M (br k) ((g y mem).resolve_left no)).trans (bd k)
  have uv := (cyc r i (l.symm ▸ rr r) n).2
  refine ⟨u,v,w,⟨⟨i,l,reverseRed M n,m⟩,j,low w (by simp) (comparable M r j uv),
    wp,h.blue f r k e hp hq,closer f r k e i j qw,?_,?_⟩,?_,?_⟩
  · intro y xy ty yp
    have tp := otherEnd f r k e.2.1 e.1 e.2.2.1 (by rw [← bd k]; exact e.2.2.2)
    have pz := (h.high _ hp).resolve_left
      (fun red ↦ sameEnd f r (br k) h.last e.1 h.right tp (reverseRed M red))
    exact h.hit f r k xy ty (step M k yp pz
      (fun red ↦ sameEnd f r (br k) h.last xy h.right ty (reverseRed M red)))
  · intro y xy ty no
    have va := low a (by simp) (fun red ↦ sameEnd f r k l h.first
      (by rw [bd k] at m; exact m) h.left (reverseRed M red))
    exact step M k va (h.below f r k xy ty) no
  · intro y mem
    exact g y (by simp [mem])
  · intro y t my mt e'
    exact h.page f r k e' (by simp [G,my]) (by simp [G,mt])

/-- The first two chains form a half-graph rooted at x. All edges from
the first to the third chain are red, with the diagonal pointing against
the strict upper triangle. The second and third chains give another
comparison table, this time with blue on the diagonal. -/
structure BoundaryTable (M : code.Rep X) (x : X) (d b c l : ℕ)
    (U V W : ℕ → X) : Prop where
  red : Red d
  blue : Blue b
  third : Blue c
  lower : Red l
  root : ∀ i, M.L x (U i) = d ∧ M.L x (V i) = 3 - d ∧ Blue (M.L x (W i))
  chains : ∀ i j, i < j →
    M.L (U i) (U j) = 7 - b ∧ M.L (V i) (V j) = 7 - b ∧ M.L (W i) (W j) = c
  diag : ∀ i, M.L (U i) (V i) = d ∧ M.L (V i) (W i) = b ∧ M.L (U i) (W i) = d
  strict : ∀ i j, i < j →
    M.L (U i) (V j) = d ∧ M.L (V i) (U j) = b ∧
    M.L (V i) (W j) = d ∧ M.L (V j) (W i) = b ∧
    M.L (W j) (U i) = d ∧ M.L (U j) (W i) = l

private theorem table (f : Flat M x) (r : Red d) (k : Blue b)
    (e : Family M x d (7 - b) (p, q)) (o : Frequent M x d b) :
    ∃ c l U V W, BoundaryTable M x d b c l U V W := by
  classical
  let good (y : X × X × X) := Row M x p d b y.1 y.2.1 y.2.2
  let rel (y z : X × X × X) :=
    M.L z.2.2 y.1 = d ∧ M.L y.2.1 z.2.2 = d ∧
    M.L y.2.1 z.2.1 = 7 - b ∧ M.L y.1 z.2.1 = d ∧ M.L z.2.1 y.2.2 = b
  have more (F : Finset (X × X × X)) (sub : ∀ y ∈ F, good y) :
      ∃ z, good z ∧ ∀ y ∈ F, rel y z := by
    let G := F.image Prod.fst ∪ F.image (fun y ↦ y.2.1) ∪ F.image (fun y ↦ y.2.2)
    obtain ⟨u,v,w,h,g,t⟩ := addRow f r k e o G
    refine ⟨(u,v,w),h,fun y i ↦ ?_⟩
    have a : y.1 ∈ G := Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst i))
    have m : y.2.1 ∈ G := Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun y ↦ y.2.1) i))
    have j : y.2.2 ∈ G := Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun y ↦ y.2.2) i)
    have row := sub y i
    have fam := row.fam
    have l := (g _ m).resolve_left (comparable M (rr r) fam.2.1 h.fam.2.1)
    have ty := otherEnd f r k fam.2.1 fam.1 fam.2.2.1 (by rw [← bd k]; exact fam.2.2.2)
    have yz := outward f (rr r) (br k) (fam.1.trans (rd r).symm) ty fam.2.1
      (reverseRed M fam.2.2.1) h.fam.2.1 l
    have yv := (cyc r fam.1 (h.fam.2.1.symm ▸ rr r) yz).2
    have vw := (g _ j).resolve_left (comparable M r row.diag yv)
    exact ⟨(t _ _ a m fam).1,(t _ _ a m fam).2,l,yv,(flip M (br k) vw).trans (bd k)⟩
  obtain ⟨s,h,g⟩ := exists_seq_of_forall_finset_exists good rel more
  let U (i) := (s i).1
  let V (i) := (s i).2.1
  let W (i) := (s i).2.2
  have row (i) : Row M x p d b (U i) (V i) (W i) := h i
  have cross (i j) (lt : i < j) :
      M.L (W j) (U i) = d ∧ M.L (V i) (W j) = d ∧
      M.L (V i) (V j) = 7 - b ∧ M.L (U i) (V j) = d ∧ M.L (V j) (W i) = b := g i j lt
  have tail (i) : Tail M x (3 - d) (U i) (7 - b) := by
    have l := (row i).fam
    exact otherEnd f r k l.2.1 l.1 l.2.2.1 (by rw [← bd k]; exact l.2.2.2)
  have red (i j) := (row i).meet _ (row j).fam.1 (tail j) (row j).bound
  have blue (i j) (lt : i < j) : Blue (M.L (W i) (W j)) := by
    have z := (row i).anchor
    have no := sameRed M (z.symm ▸ r) (z.trans (row j).anchor.symm)
    have ne : W i ≠ W j := by
      intro eq
      have e' := (row i).base
      rw [eq,(cross i j lt).2.1] at e'
      exact rb r k e'
    have nz := mt (M.eq_zero_iff _ _).mp ne
    have l : M.L (W i) (W j) < 5 := M.lt _ _
    unfold Red Blue at *
    omega
  let col (y z : X) : Fin 5 := ⟨M.L y z,M.lt _ _⟩
  obtain ⟨a,⟨c,l⟩,inc,t⟩ := thin fun i j ↦ (col (W i) (W j),col (U j) (W i))
  have cc (i j) (lt : i < j) : M.L (W (a i)) (W (a j)) = c.val :=
    congrArg (fun z ↦ z.1.val) (t i j lt)
  have ll (i j) (lt : i < j) : M.L (U (a j)) (W (a i)) = l.val :=
    congrArg (fun z ↦ z.2.val) (t i j lt)
  refine ⟨c.val,l.val,U ∘ a,V ∘ a,W ∘ a,r,k,?_,?_,fun i ↦ ?_,fun i j lt ↦ ?_,
    fun i ↦ ?_,fun i j lt ↦ ?_⟩
  · rw [← cc 0 1 (by decide)]
    exact blue _ _ (inc (by decide : 0 < 1))
  · rw [← ll 0 1 (by decide)]
    exact red _ _
  · exact ⟨(row _).fam.1,(row _).fam.2.1,(row _).blue⟩
  · have m := cross _ _ (inc lt)
    exact ⟨flip M k (closer f r k (row _).fam (row _).fam.1 (row _).diag m.2.1),
      m.2.2.1,cc i j lt⟩
  · have m := (row (a i)).fam
    exact ⟨(cyc r m.1 (m.2.1.symm ▸ rr r) (reverseRed M m.2.2.1)).2,
      (row _).base,(row _).diag⟩
  · have m := cross _ _ (inc lt)
    exact ⟨m.2.2.2.1,(row _).before _ (row _).fam.1 (tail _)
      (sameRed M (m.2.1.symm ▸ r) (m.2.1.trans (row _).diag.symm)),
      m.2.1,m.2.2.2.2,m.1,ll i j lt⟩

/-- The root may be fixed before choosing the three chains. -/
theorem boundaryTable (f : Flat M x) : ∃ d b c l U V W, BoundaryTable M x d b c l U V W := by
  have r : Red 1 := .inl rfl
  have k : Blue 3 := .inl rfl
  obtain ⟨q,i,t⟩ := hasEnd f r k
  obtain ⟨p,j,_,n⟩ := farContact r k t ∅
  have e : Family M x 1 (7 - 3) (p, q) := ⟨j,i,n,t⟩
  rcases frequent f r k e with o|o
  · exact ⟨_,_,table f r k e o⟩
  have e' : Family M x (3 - 1) (7 - (7 - 3)) (q, p) :=
    ⟨i,j,reverseRed M n,otherEnd f r k i j n t⟩
  exact ⟨_,_,table f (rr r) (br k) e' o⟩

end RACatalog.S0N2.RA79.IntervalEdge
