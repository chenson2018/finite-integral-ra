/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutFree

/-!
# Reverse contacts at the two ends of a cyclic rectangle

If opposite signed tails at p are completely red to one another,
each still has blue successors in the other order. Every pair of
these successors gives the other red diagonal of a blue square.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.RectangleEnds
open Deletion IndependentCut
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop}
  {p t u a w x y v : X} (k : Blue b) (r : Red d)

include k r

theorem before (pt : M.L p t = d) (py : M.L p y = d)
    (no : ∀ a, M.L p a = d → M.L t a = b → y ≠ a)
    (pa : M.L p a = d) (ta : M.L t a = b) : M.L y a = b := by
  have nz := mt (M.eq_zero_iff _ _).mp (no _ pa ta)
  have l : M.L y a < 5 := M.lt _ _
  have n := comparable M r py pa
  by_contra h
  have e := (flip M (br k) (show M.L y a = 7 - b by unfold Red Blue at *; omega)).trans (bd k)
  exact no _ py (step M k ta e (comparable M r pt py)) rfl

/-- Any two successors in the opposite orders give a blue square
whose red diagonals belong to cyclic triangles at p. -/
theorem square (pt : M.L p t = d) (pu : M.L p u = 3 - d)
    (rect : ∀ a w, M.L p a = d → M.L t a = b → M.L p w = 3 - d → M.L u w = b →
      M.L a w = d)
    (pa : M.L p a = d) (ta : M.L t a = b) (pw : M.L p w = 3 - d) (uw : M.L u w = b)
    (px : M.L p x = 3 - d) (ax : M.L a x = b)
    (py : M.L p y = d) (wy : M.L w y = b) :
    M.L x w = b ∧ M.L y a = b ∧ M.L y x = d := by
  have xw := before k (rr r) pu px (by
    rintro i pi ui rfl
    exact rb r k ((rect _ _ pa ta pi ui).symm.trans ax)) pw uw
  have ya := before k r pt py (by
    rintro i pi ti rfl
    exact rb r (br k) ((rect _ _ pi ti pw uw).symm.trans (flip M k wy))) pa ta
  exact ⟨xw,ya,(cyc r py (px.symm ▸ rr r) (diagonal M k ya ax xw wy)).2⟩

/-- Every signed tail has infinitely many blue successors in the
opposite signed order, even after a prescribed finite test. -/
theorem successors (pt : M.L p t = d) (F : Finset X) :
    Set.Infinite {x | M.L p x = 3 - d ∧
      ∃ a, M.L p a = d ∧ M.L t a = b ∧ Extreme M F b a ∧ M.L a x = b} := by
  classical
  intro small
  obtain ⟨a,pa,hi⟩ := extreme M r k p (insert t (F ∪ small.toFinset))
  have ta := (hi _ (by simp)).resolve_left (comparable M r pt pa)
  obtain ⟨x,px,ax⟩ := bracket M (rr r) k
    (IntervalContacts.oppositeOutside (rr r) (pa.trans (rd r).symm)).1
  have mem : x ∈ small.toFinset := small.mem_toFinset.mpr
    ⟨px,a,pa,ta,fun i e ↦ hi _ (by simp [e]),ax⟩
  have bad := hi x (by simp [mem])
  rw [flip M k ax] at bad
  unfold Red Blue at *
  omega

/-- A rectangle on final segments forces a second infinite rectangle
below both segments. The two rectangles have the same red orientation
relative to p. -/
theorem secondRectangle (pt : M.L p t = d) (pu : M.L p u = 3 - d)
    (rect : ∀ a w, M.L p a = d → M.L t a = b → M.L p w = 3 - d → M.L u w = b →
      M.L a w = d) (F : Finset X) :
    ∃ Y Z : Set X, Y.Infinite ∧ Z.Infinite ∧
      (∀ y ∈ Y, M.L p y = d ∧
        ∃ w, M.L p w = 3 - d ∧ M.L u w = b ∧ Extreme M F b w ∧ M.L w y = b) ∧
      (∀ x ∈ Z, M.L p x = 3 - d ∧
        ∃ a, M.L p a = d ∧ M.L t a = b ∧ Extreme M F b a ∧ M.L a x = b) ∧
      ∀ y ∈ Y, ∀ x ∈ Z, M.L y x = d := by
  have h := successors k (rr r) pu F
  rw [rd r] at h
  refine ⟨_,_,h,successors k r pt F,fun _ e ↦ e,fun _ e ↦ e,?_⟩
  rintro y ⟨py,w,pw,uw,_,wy⟩ x ⟨px,a,pa,ta,_,ax⟩
  exact (square k r pt pu rect pa ta pw uw px ax py wy).2.2

variable (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ i, H i → ¬ W i)
  (lp : L p) (wv : W v) (pv : M.L p v = b)
  (pt : M.L p t = d) (pu : M.L p u = 3 - d)
  (rect : ∀ a w, M.L p a = d → M.L t a = b → M.L p w = 3 - d → M.L u w = b →
    H a ∧ W w ∧ M.L a w = d)

include cov cut ind apart lp wv pv pt pu rect

theorem upper (pa : M.L p a = d) (ta : M.L t a = b) :
    H a ∧ ¬ Repeat M W b a a ∧
    (∀ w, W w → M.L v w = b → Red (M.L a w)) ∧
    ∀ w, W w → M.L v w = b → ∀ y, M.L p y = d → M.L w y = b → L y := by
  classical
  obtain ⟨w,pw,top⟩ := extreme M (rr r) k p {u}
  have ha := (rect _ _ pa ta pw ((top _ (by simp)).resolve_left (comparable M (rr r) pu pw))).1
  have ra : Red (M.L p a) := pa.symm ▸ r
  have no : ¬ Repeat M W b a a := by
    intro rep
    obtain ⟨s,ws,hi,as',_⟩ := rep {v}
    obtain ⟨j,_,pj,tail⟩ := fibreTail k cov cut ind ha lp ra wv pv ws
      ((hi _ (by simp)).resolve_left (ind _ _ wv ws)) as'
    obtain ⟨h,ph,g⟩ := extreme M r k p {j,t}
    have wh := (tail h (ph.trans pa.symm)
      ((g _ (by simp)).resolve_left (comparable M r (pj.trans pa) ph))).1
    exact apart _ (rect _ _ ph ((g _ (by simp)).resolve_left (comparable M r pt ph))
      pw ((top _ (by simp)).resolve_left (comparable M (rr r) pu pw))).1 wh
  have m := nonrecurrent k cov cut ind ha lp ra wv pv no
  exact ⟨ha,no,m.1,fun i h e y py ↦ m.2 i h e y (py.trans pa.symm)⟩

omit cov cut ind apart lp wv pv in
/-- The witnesses on the incoming side all recur together. -/
theorem simultaneous (F : Finset X) :
    ∃ w, W w ∧ Extreme M F b w ∧ M.L p w = 3 - d ∧ M.L u w = b ∧
      ∀ x ∈ F, M.L p x = 3 - d → M.L x w = b := by
  classical
  obtain ⟨a,pa,hi⟩ := extreme M r k p {t}
  obtain ⟨w,pw,top⟩ := extreme M (rr r) k p (insert u F)
  have uw := (top _ (by simp)).resolve_left (comparable M (rr r) pu pw)
  have ww := (rect a w pa ((hi _ (by simp)).resolve_left (comparable M r pt pa)) pw uw).2.1
  have high : Extreme M F b w := fun i e ↦ top _ (Finset.mem_insert_of_mem e)
  exact ⟨w,ww,high,pw,uw,fun i e pi ↦ (high i e).resolve_left (comparable M (rr r) pi pw)⟩

/-- The reverse diagonal always starts in L. Its other endpoint either
recurs from H or lies in W before the chosen exit. -/
theorem positions (pa : M.L p a = d) (ta : M.L t a = b)
    (pw : M.L p w = 3 - d) (uw : M.L u w = b) (vw : M.L v w = b)
    (px : M.L p x = 3 - d) (ax : M.L a x = b)
    (py : M.L p y = d) (wy : M.L w y = b) :
    L y ∧ M.L x w = b ∧ M.L y a = b ∧ M.L y x = d ∧
      ((H x ∧ Repeat M W b x x) ∨ (W x ∧ M.L x v = b)) := by
  classical
  obtain ⟨ha,_,hit,low⟩ := upper k r cov cut ind apart lp wv pv pt pu rect pa ta
  obtain ⟨xw,ya,yx⟩ := square k r pt pu
    (fun i j pi ti pj uj ↦ (rect i j pi ti pj uj).2.2) pa ta pw uw px ax py wy
  refine ⟨low w (rect a w pa ta pw uw).2.1 vw y py wy,xw,ya,yx,?_⟩
  rcases (cov x).resolve_left (fun l ↦ cut _ _ ha l ax) with h|h
  · left
    refine ⟨h,fun F ↦ ?_⟩
    obtain ⟨j,wj,hi,_,_,test⟩ := simultaneous k r pt pu rect (insert x F)
    have xj := test _ (by simp) px
    exact ⟨j,wj,fun i e ↦ hi _ (Finset.mem_insert_of_mem e),xj,xj⟩
  have n : M.L v x ≠ b := fun e ↦ rb (hit x h e) k ax
  have ne : v ≠ x := by intro e; rw [← e,pv] at px; exact rb (rr r) k px.symm
  have nz := mt (M.eq_zero_iff _ _).mp ne
  have l : M.L v x < 5 := M.lt _ _
  have nr := ind v x wv h
  exact .inr ⟨h,(flip M (br k) (show M.L v x = 7 - b by unfold Red Blue at *; omega)).trans (bd k)⟩

/-- The square can be realized with both original vertices arbitrarily
high. In particular the reverse diagonal starts above a member of W
that passes any prescribed finite test. -/
theorem reverseContacts (F : Finset X) :
    ∃ a w x y, H a ∧ W w ∧ L y ∧ Extreme M F b a ∧ Extreme M F b w ∧
      M.L p a = d ∧ M.L p w = 3 - d ∧ M.L p x = 3 - d ∧ M.L p y = d ∧
      M.L a w = d ∧ M.L y x = d ∧
      M.L a x = b ∧ M.L x w = b ∧ M.L w y = b ∧ M.L y a = b ∧
      ((H x ∧ Repeat M W b x x) ∨ (W x ∧ M.L x v = b)) := by
  classical
  obtain ⟨a,pa,hi⟩ := extreme M r k p (insert t F)
  have ta := (hi _ (by simp)).resolve_left (comparable M r pt pa)
  obtain ⟨w,ww,top,pw,uw,_⟩ := simultaneous k r pt pu rect (insert v F)
  have vw := (top _ (by simp)).resolve_left (ind _ _ wv ww)
  obtain ⟨x,px,ax⟩ := bracket M (rr r) k (IntervalContacts.oppositeOutside (rr r)
    (pa.trans (rd r).symm)).1
  obtain ⟨y,py,wy⟩ := bracket M r k (IntervalContacts.oppositeOutside r pw).1
  obtain ⟨ly,xw,ya,yx,loc⟩ := positions k r cov cut ind apart lp wv pv pt pu rect
    pa ta pw uw vw px ax py wy
  obtain ⟨ha,_,aw⟩ := rect _ _ pa ta pw uw
  exact ⟨a,w,x,y,ha,ww,ly,fun i e ↦ hi _ (Finset.mem_insert_of_mem e),
    fun i e ↦ top _ (Finset.mem_insert_of_mem e),pa,pw,px,py,aw,yx,ax,xw,wy,ya,loc⟩

/-- A single lower successor sends the required red arrow to every
tested upper point of the opposite sign. -/
theorem reverseSample (F : Finset X) :
    ∃ w y, W w ∧ Extreme M F b w ∧ M.L p w = 3 - d ∧ M.L u w = b ∧
      L y ∧ M.L w y = b ∧ M.L p y = d ∧
      (∀ i ∈ F, H i → M.L p i = 3 - d → M.L y i = d) ∧
      ∀ a, M.L p a = d → M.L t a = b → M.L y a = b := by
  classical
  obtain ⟨a,pa,hi⟩ := extreme M r k p {t}
  have ta := (hi _ (by simp)).resolve_left (comparable M r pt pa)
  obtain ⟨w,ww,top,pw,uw,rule⟩ := simultaneous k r pt pu rect (insert v F)
  have vw := (top _ (by simp)).resolve_left (ind _ _ wv ww)
  obtain ⟨y,py,wy⟩ := bracket M r k (IntervalContacts.oppositeOutside r pw).1
  have ly := (upper k r cov cut ind apart lp wv pv pt pu rect pa ta).2.2.2 _ ww vw _ py wy
  refine ⟨w,y,ww,fun i e ↦ top _ (Finset.mem_insert_of_mem e),pw,uw,ly,wy,py,?_,?_⟩
  · intro i e h pi
    have iw := rule _ (Finset.mem_insert_of_mem e) pi
    have red : Red (M.L i y) := by_contra fun n ↦ cut _ _ h ly (step M k iw wy n)
    exact (cyc r py (pi.symm ▸ rr r) (reverseRed M red)).2
  intro j pj tj
  exact before k r pt py (by
    rintro i pi ti rfl
    exact rb r (br k) ((rect _ _ pi ti pw uw).2.2.symm.trans (flip M k wy))) pj tj

omit cov cut ind apart lp wv pv in
/-- A blue successor of a point on the separator tail has an exit
back to that same tail. -/
theorem exit (pw : M.L p w = 3 - d) (uw : M.L u w = b)
    (py : M.L p y = d) (wy : M.L w y = b) :
    ∃ s, W s ∧ M.L p s = 3 - d ∧ M.L u s = b ∧ M.L y s = b := by
  obtain ⟨s,ps,ys⟩ := bracket M (rr r) k
    (IntervalContacts.oppositeOutside (rr r) (py.trans (rd r).symm)).1
  have ws := step M k wy ys (comparable M (rr r) pw ps)
  have us := step M k uw ws (comparable M (rr r) pu ps)
  obtain ⟨a,pa,hi⟩ := extreme M r k p {t}
  have ww := (rect _ _ pa ((hi _ (by simp)).resolve_left (comparable M r pt pa)) ps us).2.1
  exact ⟨s,ww,ps,us,ys⟩

omit apart lp wv pv in
/-- At an upper neighbour i of the opposite sign, a lower successor
y generates a tail with all returns in the fibre of i. -/
theorem successor {i : X} (hi : H i) (pi : M.L p i = 3 - d)
    (pw : M.L p w = 3 - d) (uw : M.L u w = b) (wy : M.L w y = b)
    (ly : L y) (py : M.L p y = d) (yi : M.L y i = d) :
    ∃ t, W t ∧ M.L y t = d ∧ ∀ h, M.L y h = d → M.L t h = b →
      W h ∧ M.L i h = b ∧ ∀ q, M.L h q = b → M.L q y = b → Fibre M L W b i q := by
  classical
  obtain ⟨s,ws,_,_,ys⟩ := exit k r pt pu rect pw uw py wy
  obtain ⟨j,wj,top,_,_,rule⟩ := simultaneous k r pt pu rect {s,i}
  have sj := (top _ (by simp)).resolve_left (ind _ _ ws wj)
  obtain ⟨t,wt,yt,tail⟩ := fibreTail k cov cut ind hi ly (yi.symm ▸ r)
    ws ys wj sj (rule _ (by simp) pi)
  exact ⟨t,wt,yt.trans yi,fun h yh ↦ tail h (yh.trans yi.symm)⟩

/-- Infinitely many lower points form cyclic triangles with p and
every tested upper neighbour of the opposite sign. They all precede
the entire upper tail in the signed order at p. -/
theorem infiniteReverseSample (F : Finset X) :
    Set.Infinite {y | L y ∧ M.L p y = d ∧
      (∃ w, W w ∧ Extreme M F b w ∧ M.L p w = 3 - d ∧ M.L u w = b ∧ M.L w y = b) ∧
      (∀ i ∈ F, H i → M.L p i = 3 - d → M.L y i = d) ∧
      ∀ a, M.L p a = d → M.L t a = b → M.L y a = b} := by
  classical
  intro small
  obtain ⟨w,y,ww,hi,pw,uw,ly,wy,py,test,low⟩ :=
    reverseSample k r cov cut ind apart lp wv pv pt pu rect (F ∪ small.toFinset)
  have mem : y ∈ small.toFinset := small.mem_toFinset.mpr
    ⟨ly,py,⟨w,ww,fun i e ↦ hi _ (Finset.mem_union_left _ e),pw,uw,wy⟩,
      fun i e ↦ test i (Finset.mem_union_left _ e),low⟩
  have bad := hi y (Finset.mem_union_right _ mem)
  rw [flip M k wy] at bad
  unfold Red Blue at *
  omega

/-- A rectangle at p produces infinitely many red neighbours inside
the iteration, of the sign opposite to the separator tail at p.
Each shares all the tested upper neighbours of the other sign. -/
theorem infiniteBetween (F : Finset X) :
    Set.Infinite {y | Between M L W b F y ∧ M.L p y = d ∧
      ∀ i ∈ F, H i → M.L p i = 3 - d → M.L y i = d ∧
        ∃ t, W t ∧ M.L y t = d ∧ ∀ h, M.L y h = d → M.L t h = b →
          W h ∧ M.L i h = b ∧ ∀ q, M.L h q = b → M.L q y = b → Fibre M L W b i q} := by
  apply (infiniteReverseSample k r cov cut ind apart lp wv pv pt pu rect F).mono
  rintro y ⟨ly,py,⟨w,ww,top,pw,uw,wy⟩,test,_⟩
  obtain ⟨s,ws,_,_,ys⟩ := exit k r pt pu rect pw uw py wy
  refine ⟨⟨ly,⟨w,ww,top,wy⟩,s,ws,ys⟩,py,fun i e hi pi ↦ ?_⟩
  have yi := test _ e hi pi
  exact ⟨yi,successor k r cov cut ind pt pu rect hi pi pw uw wy ly py yi⟩

end RACatalog.S0N2.RA79.RectangleEnds
