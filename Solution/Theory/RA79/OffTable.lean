/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OffTableData

/-! # Exclusion of three different colours in a limiting return -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OffTable

-- Rows in high, low, middle order, without a colour.
private def row (i : ℕ) : ℕ :=
  [141,142,144,211,212,213,214,241,242,244,311,312,313,321,322,323,341,342].getD i 0

private def hi (i : ℕ) := row i / 100
private def lo (i : ℕ) := row i / 10 % 10
private def mid (i : ℕ) := row i % 10

private theorem classify :
    ∀ a b c : Fin 5, (Red a.val ∨ a.val = 3) → (Red b.val ∨ b.val = 4) → c.val ≠ 0 →
      code.cyc a.val 2 b.val = true → code.cyc a.val 3 c.val = true →
      code.cyc c.val 3 b.val = true →
      ∃ i : Fin 18, hi i = a.val ∧ lo i = b.val ∧ mid i = c.val := by
  unfold Red
  decide +kernel

private theorem start : ∀ i j d, i ∈ List.range 18 → j ∈ List.range 18 → d ∈ List.range 5 →
    (code.cyc d (hi j) (hi i) && code.cyc d (lo j) (lo i) &&
      code.cyc d (mid j) (mid i)) = true → (first i d).testBit j = true := by
  have check : (List.range 18).all (fun i ↦ (List.range 18).all fun j ↦
      (List.range 5).all fun d ↦ !(code.cyc d (hi j) (hi i) &&
      code.cyc d (lo j) (lo i) && code.cyc d (mid j) (mid i)) ||
      (first i d).testBit j) = true := by decide +kernel
  simp only [List.all_eq_true,Bool.or_eq_true] at check
  intro i j d u v w q
  exact (check i u j v d w).resolve_left (by simp [q])

-- Nonzero tags specify the ordinary rows together with their colours.
private def idx (i : ℕ) : ℕ :=
  [0,1,2,2,5,6,7,9,9,11,12,12,13,15,15,16,16,17,17].getD i 0
private def col (i : ℕ) : ℕ :=
  [3,1,1,2,2,2,1,1,2,0,0,2,0,0,2,0,1,0,1].getD i 3

private theorem tag : ∀ r : Fin 18, ∀ k : Fin 3,
    (stable r 0).testBit r = true →
    (Red (hi r) → k ≠ 0) → (Red (lo r) → k ≠ 1) → (Red (mid r) → k ≠ 2) →
    ∃ i : Fin 19, i.val ≠ 0 ∧ idx i = r.val ∧ col i = k.val ∧
      (Red (mid r) → wall i = true) := by
  unfold Red
  decide +kernel

private def covers (g : Graph) (b : ℕ) : Prop :=
  (g 0 0).testBit 0 = true ∧
  (∀ i j : Fin 19, ∀ d : Fin 5, i.val ≠ 0 → j.val ≠ 0 →
    (d.val = 0 → i = j) → (Red d.val → col i ≠ col j) →
    (stable (idx i) d).testBit (idx j) = true → (g i d).testBit j = true) ∧
  (∀ r : Fin 18, ∀ i : Fin 19, ∀ d : Fin 5, i.val ≠ 0 → d.val ≠ 0 →
    max 2 (mid r) = b → (stable r 0).testBit r = true →
    ((stable r d).testBit (idx i) = true → (g 0 d).testBit i = true) ∧
    ((stable (idx i) d).testBit r = true → (g i d).testBit 0 = true))

set_option synthInstance.maxSize 1024 in
private theorem casesOk : covers base2 2 ∧ covers base3 3 ∧ covers base4 4 := by
  refine ⟨?_,?_,?_⟩ <;> unfold covers Red <;>
  decide +kernel

variable {X : Type*} {M : code.Rep X} {t : X → ℕ} {g : Graph} {n : ℕ}

private theorem transfer {h : Graph} (s : Supports M t g)
    (lt : ∀ x, t x < n) (ok : same n g h = true) : Supports M t h := by
  simp only [same,List.all_eq_true,List.mem_range,beq_iff_eq] at ok
  intro x y
  rw [← ok (t x) (lt x) (M.L x y) (M.lt x y)]
  exact s x y

private theorem present {jobs : ℕ → ℕ × ℕ} (s : Supports M t g)
    (lt : ∀ x, t x < 95) (x y : X) :
    absent (execute g jobs) (t x) (t y) (M.L x y) = false := by
  have a := ((s.expand lt x).init 475).play (lift_lt lt M x)
    (jobs (t x)).1 (jobs (t x)).2 y y
  rw [M.L_self] at a
  unfold restrict at a
  rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight] at a
  unfold absent execute
  unfold lift at a
  revert a
  generalize (expand 95 g (t x) (95*M.L x y+t y) 0).testBit _ = b
  generalize (play 475 _ _ _ _).testBit _ = c
  cases b <;> cases c <;> decide

private theorem finish {h : Graph} {jobs : ℕ → ℕ × ℕ} {k u : ℕ}
    (s : Supports M t g) (lt : ∀ x, t x < 19) (e : X) (ze : t e = 0)
    (ok : same 95 (restrict 95 (expand 19 g 0) (play 95 (expand 19 g 0) 0 k u)) h = true)
    (clear : clean h (execute h jobs) = true) :
    Independent M (fun x ↦ wall (t x) = true) := by
  have a := s.expand lt e
  rw [ze] at a
  have bound := lift_lt lt M e
  have v := transfer ((a.init 95).play bound k u) bound ok
  let f := lift 19 t M e
  have wf (x) (w : wall (t x) = true) : wall (f x) = true := by
    simp only [wall,f,lift,Nat.mul_add_mod,Nat.mod_eq_of_lt (lt x)]
    simpa only [wall,Nat.mod_eq_of_lt (lt x)] using w
  have no (x y) (wx : wall (t x) = true) (wy : wall (t y) = true) (xy : M.L x y = 1) : False := by
    have yx : M.L y x = 2 := by rw [M.L_conv sound.lawful,xy]; rfl
    have ax := present (jobs := jobs) v bound x y
    have ay := present (jobs := jobs) v bound y x
    have loop := v x x
    have edge := v x y
    change (h (f x) _).testBit (f x) = true at loop
    change (h (f x) _).testBit (f y) = true at edge
    change absent _ (f x) (f y) _ = false at ax
    change absent _ (f y) (f x) _ = false at ay
    rw [M.L_self] at loop
    rw [xy] at edge ax
    rw [yx] at ay
    unfold clean at clear
    have r := List.all_eq_true.mp clear (f x) (List.mem_range.mpr (bound x))
    simp only [wf x wx,loop,Bool.not_true,Bool.false_or] at r
    have z := List.all_eq_true.mp r (f y) (List.mem_range.mpr (bound y))
    simp only [wf y wy,edge,ax,ay,Bool.not_true,Bool.false_or] at z
    contradiction
  rintro x y wx wy (xy | xy)
  · exact no x y wx wy xy
  · exact no y x wy wx (by rw [M.L_conv sound.lawful,xy]; rfl)

/-- An ordinary red edge in the middle wall is incompatible with three
different colours on the return. -/
theorem independent (M : code.Rep X) (e : X) (k : X → Fin 3)
    (p : OffPoint M e k) : OffPoint.RowCheck M e k := by
  intro a b c rows colors edges
  have get (x : X) :
      ∃ i : Fin 18, hi i = a x ∧ lo i = b x ∧ mid i = c x := by
    obtain ⟨h,l,w,lt,hl,hw,wl⟩ := rows x
    exact classify ⟨a x,by unfold Red at h; omega⟩ ⟨b x,by unfold Red at l; omega⟩
      ⟨c x,lt⟩ h l w hl hw wl
  choose r high low middle using get
  have init : Supports M (fun x ↦ (r x).val) first := by
    intro x y
    apply start _ _ _ (List.mem_range.mpr (r x).isLt) (List.mem_range.mpr (r y).isLt)
      (List.mem_range.mpr (M.lt x y))
    obtain ⟨h,l,w⟩ := edges x y
    simp [high,low,middle,h,l,w]
  have bd (x : X) := (r x).isLt
  have s := transfer ((init.init 18).play bd _ _) bd stableOk
  have loop (x : X) : (stable (r x) 0).testBit (r x) = true := by
    have q := s x x
    rw [M.L_self] at q
    exact q
  have getTag (x : X) :
      ∃ i : Fin 19, (x = e → i.val = 0) ∧
      (x ≠ e → i.val ≠ 0 ∧ idx i = (r x).val ∧ col i = (k x).val ∧
        (Red (c x) → wall i = true)) := by
    by_cases o : x = e
    · exact ⟨0,fun _ ↦ rfl,fun f ↦ (f o).elim⟩
    obtain ⟨h,l,w⟩ := colors x o
    rw [← high x] at h
    rw [← low x] at l
    rw [← middle x] at w ⊢
    obtain ⟨i,ti⟩ := tag (r x) (k x) (loop x) h l w
    exact ⟨i,fun f ↦ (o f).elim,fun _ ↦ ti⟩
  choose u exc ord using getTag
  let t := fun x ↦ (u x).val
  have ub (x : X) : t x < 19 := (u x).isLt
  have ze := exc e rfl
  have supp {g : Graph} {q : ℕ} (ok : covers g q) (qeq : max 2 (mid (r e)) = q) :
      Supports M t g := by
    intro x y
    have edge : (stable (r x) (M.L x y)).testBit (r y) = true := s x y
    change (g (u x) (M.L x y)).testBit (u y) = true
    by_cases ox : x = e
    · subst x
      rw [ze]
      by_cases oy : y = e
      · subst y
        rw [ze,M.L_self]
        exact ok.1
      obtain ⟨ny,ry,_⟩ := ord y oy
      apply (ok.2.2 (r e) (u y) ⟨_,M.lt e y⟩ ny
        (mt (M.eq_zero_iff _ _).mp (Ne.symm oy)) qeq (loop e)).1
      rw [ry]
      exact edge
    obtain ⟨nx,rx,cx,_⟩ := ord x ox
    by_cases oy : y = e
    · subst y
      rw [ze]
      apply (ok.2.2 (r e) (u x) ⟨_,M.lt x e⟩ nx
        (mt (M.eq_zero_iff _ _).mp ox) qeq (loop e)).2
      rw [rx]
      exact edge
    obtain ⟨ny,ry,cy,_⟩ := ord y oy
    refine ok.2.1 (u x) (u y) ⟨_,M.lt x y⟩ nx ny
      (fun f ↦ congrArg u ((M.eq_zero_iff _ _).mp f)) ?_ ?_
    · rw [cx,cy]
      exact fun red eq ↦ p ox oy red (Fin.ext eq)
    · rw [rx,ry]
      exact edge
  have independentWall : Independent M (fun x ↦ wall (t x) = true) := by
    have lt := (rows e).2.2.2.1
    rw [← middle e] at lt
    have alt : max 2 (mid (r e)) = 2 ∨ max 2 (mid (r e)) = 3 ∨ max 2 (mid (r e)) = 4 := by
      omega
    rcases alt with h | h | h
    · exact finish (supp casesOk.1 h) ub e ze mid2Ok clear2
    · exact finish (supp casesOk.2.1 h) ub e ze mid3Ok clear3
    · exact finish (supp casesOk.2.2 h) ub e ze mid4Ok clear4
  exact fun x y hx hy ↦ independentWall x y ((ord x hx.1).2.2.2 hx.2)
    ((ord y hy.1).2.2.2 hy.2)

end RACatalog.S0N2.RA79.OffTable
