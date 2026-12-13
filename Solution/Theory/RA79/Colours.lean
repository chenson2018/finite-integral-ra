/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Three

/-!
# Red contacts in a proper three-colouring of 79₈₃
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X) {k : X → Fin 3} (proper : ProperThree M k)

include proper in
private theorem third {x y : X} {i : Fin 3} (diff : k x ≠ k y)
    (ix : k x ≠ i) (iy : k y ≠ i) {a : ℕ} (ra : Red a) (ne : M.L x y ≠ a) :
    ∃ z, k z = i ∧ M.L x z = a ∧ M.L z y = a := by
  have nz : M.L x y ≠ 0 := fun e ↦ diff (congrArg k ((M.eq_zero_iff _ _).mp e))
  have lt : a < code.k := by change a < 5; unfold Red at ra; omega
  have valid : ∀ u v : Fin 5, (u.val = 1 ∨ u.val = 2) → v.val ≠ 0 → v.val ≠ u.val →
      code.cyc u u v = true := by decide +kernel
  obtain ⟨z,xz,zy⟩ := M.wit x y a a lt lt
    (valid ⟨a,lt⟩ ⟨_,M.lt _ _⟩ ra nz ne)
  have dx := proper x z (xz.symm ▸ ra)
  have dy := proper z y (zy.symm ▸ ra)
  exact ⟨z,by omega,xz,zy⟩

include proper in
/-- Both red signs occur from every vertex into each of the other colours.
The red bridge of a prescribed sign between two colours must use the third. -/
theorem signedContact (x : X) {i : Fin 3} (ix : k x ≠ i) {a : ℕ} (ra : Red a) :
    ∃ z, k z = i ∧ M.L x z = a := by
  classical
  by_contra no
  obtain ⟨b,xb,_⟩ := extreme M ra (.inl rfl) x ∅
  have ib : k b ≠ i := fun h ↦ no ⟨b,h,xb⟩
  have diff := proper x b (xb.symm ▸ ra)
  -- If the sign is absent in i, it is forced everywhere in the colour of b.
  have uniform (y) (hy : k y = k b) : M.L x y = a := by
    by_contra ne
    obtain ⟨z,hz,xz,_⟩ := third M proper (y := y) (by omega) ix (by omega) ra ne
    exact no ⟨z,hz,xz⟩
  have rev : Red (code.conv a) := by
    unfold Red
    rcases ra with h | h <;> rw [h] <;> decide +kernel
  have opp : a ≠ code.conv a := by rcases ra with h | h <;> rw [h] <;> decide
  have other (y) (hy : k y = i) : M.L x y = code.conv a := by
    by_contra ne
    obtain ⟨z,hz,xz,_⟩ := third M proper (y := y) (by omega) diff (by omega) rev ne
    exact opp ((uniform z hz).symm.trans xz)
  -- A blue midpoint must have the colour of x. Its blue edge to b
  -- then forces the wrong red sign from b into the third colour.
  obtain ⟨t,xt,tb⟩ := middle M (.inl rfl) (x := x) (y := b) (xb.symm ▸ ra)
  have kx : k t = k x := by
    have nt : k t ≠ i := by
      intro e
      have := other t e
      unfold Red at rev
      omega
    have nb : k t ≠ k b := by
      intro e
      have := uniform t e
      unfold Red at ra
      omega
    omega
  obtain ⟨z,hz,tz,zb⟩ := third M proper (x := t) (y := b) (by omega) (by omega) ib ra
    (by unfold Red at ra; omega)
  exact sameRed M (x := x) (y := z) (z := b) (xb.symm ▸ ra) (xb.trans zb.symm)
    ((other z hz).symm ▸ rev)

include proper in
/-- A finite set that controls the red neighbours of any point covering
the whole of one colour on that set. -/
theorem colourTest (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ z i, (∀ y ∈ G, k y = i → Red (M.L y z)) →
      ∀ x ∈ F, Red (M.L x z) → k x = i := by
  classical
  have pick (x : X) (i : Fin 3) :
      ∃ u v, k x ≠ i → k u = i ∧ k v = i ∧ M.L x u = 1 ∧ M.L x v = 2 := by
    by_cases e : k x = i
    · exact ⟨x,x,fun ne ↦ (ne e).elim⟩
    obtain ⟨u,cu,xu⟩ := signedContact M proper x e (.inl rfl)
    obtain ⟨v,cv,xv⟩ := signedContact M proper x e (.inr rfl)
    exact ⟨u,v,fun _ ↦ ⟨cu,cv,xu,xv⟩⟩
  choose u v h using pick
  let G (x) := Finset.univ.image (u x) ∪ Finset.univ.image (v x)
  refine ⟨F ∪ F.biUnion G,Finset.subset_union_left,fun z i all x fx r ↦ ?_⟩
  by_contra ne
  obtain ⟨cu,cv,xu,xv⟩ := h x i ne
  have inc {y} (gy : y ∈ G x) : y ∈ F ∪ F.biUnion G :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,fx,gy⟩)
  rcases r with e | e
  · exact comparable M (.inl rfl) xu e
      (all _ (inc (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) cu)
  · exact comparable M (.inr rfl) xv e
      (all _ (inc (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) cv)

/-- Contacts in all other colours on the indicated finite set. -/
def Mixed (k : X → Fin 3) (F : Finset X) (z : X) :=
  ∀ i, i ≠ k z → ∃ x ∈ F, k x = i ∧ Red (M.L x z)

namespace Three

private theorem covers {l h w : X} {G : Finset X} (r : Return M G l h w)
    {x} (hx : x ∈ G) (nr : ¬ Red (M.L x w)) :
    Red (M.L x l) ∨ Red (M.L x h) := by
  by_cases a : Red (M.L x l)
  · exact .inl a
  by_cases b : Red (M.L x h)
  · exact .inr b
  have xw := step M (.inl rfl) ((r.high x hx).resolve_left b) r.up nr
  have xl := step M (.inl rfl) xw r.down a
  exact (a ((r.low x hx).resolve_right (by omega))).elim

include proper in
private theorem middleMisses [Nonempty X] :
    ∃ G : Finset X, ∀ l h w, Return M G l h w →
      ∀ i, ∃ x ∈ G, k x = i ∧ ¬ Red (M.L x w) := by
  classical
  obtain ⟨F,t⟩ := finiteTest M 1
  obtain ⟨G,sub,test⟩ := colourTest M proper F
  refine ⟨G,fun l h w r i ↦ ?_⟩
  obtain ⟨J,n,all⟩ := t l h w ⟨r.edge,r.up,r.down,fun x e ↦ r.low x (sub e),
    fun x e ↦ r.high x (sub e)⟩
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  obtain ⟨a,b,e,f,g⟩ := all p hp
  by_contra! no
  have k1 := test w i no _ a (reverseRed M (.inl g))
  have k2 := test w i no _ b (.inl f)
  exact proper _ _ (.inl e) (k1.trans k2.symm)

end Three

/-- The red contacts on F are exactly the indicated colour. -/
def Pure (k : X → Fin 3) (F : Finset X) (z : X) (i : Fin 3) :=
  ∀ x ∈ F, Red (M.L x z) ↔ k x = i

include proper in
/-- One test works for both directions. The extreme of the middle point's
colour has red contacts of both other colours. The opposite extreme sees
precisely the middle point's colour in red. -/
theorem returnColours [Nonempty X] (T : Finset X) :
    ∃ F G : Finset X, T ⊆ F ∧ F ⊆ G ∧ (∀ i, ∃ x ∈ F, k x = i) ∧
      ∀ l h w, Return M G l h w →
        (k w = k h ∧ Mixed M k F h ∧ Pure M k F l (k h)) ∨
        (k w = k l ∧ Mixed M k F l ∧ Pure M k F h (k l)) := by
  classical
  obtain ⟨A,miss⟩ := Three.middleMisses M proper
  obtain ⟨B,two⟩ := twoColours M k proper
  let F := T ∪ A
  obtain ⟨D,fd,test⟩ := colourTest M proper F
  let G := D ∪ B
  have fg := fd.trans (Finset.subset_union_left (s₁ := D) (s₂ := B))
  refine ⟨F,G,Finset.subset_union_left,fg,?_,fun l h w r ↦ ?_⟩
  · obtain ⟨root⟩ := ‹Nonempty X›
    obtain ⟨l,h,w,r,_⟩ := returns M root (.inl rfl) (.inl rfl) A
    intro i
    obtain ⟨x,hx,e,_⟩ := miss l h w r i
    exact ⟨x,Finset.mem_union_right _ hx,e⟩
  have restrict {C} (sub : C ⊆ G) : Return M C l h w :=
    ⟨r.edge,r.up,r.down,fun x e ↦ r.low x (sub e),fun x e ↦ r.high x (sub e)⟩
  have split (a b : X) (eq : k w = k a)
      (cover : ∀ x ∈ D, ¬ Red (M.L x w) → Red (M.L x a) ∨ Red (M.L x b)) :
      Mixed M k F a ∧ Pure M k F b (k a) := by
    have all (x) (dx : x ∈ D) (e : k x = k a) : Red (M.L x b) :=
      (cover x dx (fun t ↦ proper _ _ t (e.trans eq.symm))).resolve_left
        (fun t ↦ proper _ _ t e)
    have mono := test b (k a) all
    refine ⟨fun i ne ↦ ?_,fun x fx ↦ ⟨mono x fx,all x (fd fx)⟩⟩
    obtain ⟨x,ax,xi,nr⟩ := miss l h w (restrict (Finset.subset_union_right.trans fg)) i
    have fx : x ∈ F := Finset.mem_union_right _ ax
    exact ⟨x,fx,xi,(cover x (fd fx) nr).resolve_right fun t ↦ ne (xi.symm.trans (mono x fx t))⟩
  rcases two l h w (restrict Finset.subset_union_right) with eq | eq
  · exact .inl ⟨eq,split h l eq fun _ e n ↦
      (Three.covers M r (Finset.mem_union_left _ e) n).symm⟩
  · exact .inr ⟨eq,split l h eq fun _ e n ↦
      Three.covers M r (Finset.mem_union_left _ e) n⟩

theorem exclusive {F : Finset X} {i : Fin 3} {z : X} (p : Pure M k F z i) :
    ¬ Mixed M k F z := by
  intro m
  obtain ⟨j,ji,jz⟩ : ∃ j : Fin 3, j ≠ i ∧ j ≠ k z := by
    have : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
    exact this i (k z)
  obtain ⟨x,hx,e,r⟩ := m j jz
  exact ji (e.symm.trans ((p x hx).mp r))

/-- Points of another colour with a missing blue direction to i. -/
def Barrier (k : X → Fin 3) (i : Fin 3) (b : ℕ) (x : X) :=
  k x ≠ i ∧ ∀ y, k y = i → M.L x y ≠ b

/-- A point in this set has no red neighbour in the same barrier. -/
def Isolated (k : X → Fin 3) (i : Fin 3) (b : ℕ) (x : X) :=
  Barrier M k i b x ∧ ∀ y, Barrier M k i b y → ¬ Red (M.L x y)

include proper in
/-- The test sets of `returnColours` also force global restrictions on blue
directions. A low point seeing just colour i in red has no blue exit into i.
Dually a high point seeing just i in red has no blue entrance from i. -/
theorem colourCuts [Nonempty X] (T : Finset X) :
    ∃ F G : Finset X, T ⊆ F ∧ F ⊆ G ∧ (∀ i, ∃ x ∈ F, k x = i) ∧
      (∀ l h w, Return M G l h w →
        (k w = k h ∧ Mixed M k F h ∧ Pure M k F l (k h)) ∨
        (k w = k l ∧ Mixed M k F l ∧ Pure M k F h (k l))) ∧
      (∀ l i, (∀ y ∈ G, Red (M.L y l) ∨ M.L y l = 4) → Pure M k F l i →
        Isolated M k i 3 l) ∧
      (∀ h i, (∀ y ∈ G, Red (M.L y h) ∨ M.L y h = 3) → Pure M k F h i →
        Isolated M k i 4 h) := by
  classical
  obtain ⟨F,G,tf,fg,full,test⟩ := returnColours M proper T
  have unique {z i j} (a : Pure M k F z i) (b : Pure M k F z j) : i = j := by
    obtain ⟨y,fy,yi⟩ := full i
    exact yi.symm.trans ((b y fy).mp ((a y fy).mpr yi))
  have diff {z i} (p : Pure M k F z i) : k z ≠ i := by
    obtain ⟨y,fy,yi⟩ := full i
    exact fun e ↦ proper _ _ ((p y fy).mpr yi) (yi.trans e.symm)
  refine ⟨F,G,tf,fg,full,test,?_,?_⟩
  · intro l i low mono
    refine ⟨⟨diff mono,?_⟩,?_⟩
    · intro x xi lx
      obtain ⟨h,lh,top⟩ := extreme M (.inl rfl) (.inl rfl) l (insert x G)
      have r : Red (M.L l h) := .inl lh
      obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) (reverseRed M r)
      have ret : Return M G l h w :=
        ⟨r,hw,wl,low,fun y e ↦ top y (Finset.mem_insert_of_mem e)⟩
      obtain ⟨wh,_,p⟩ := (test l h w ret).resolve_right fun t ↦ exclusive M mono t.2.1
      have xh := xi.trans (unique mono p)
      have e := (top x (by simp)).resolve_left fun t ↦ proper _ _ t xh
      have xw := step M (.inl rfl) e hw (fun t ↦ proper _ _ t (xh.trans wh.symm))
      have diag := step M (.inl rfl) wl lx (fun t ↦ proper _ _ t (wh.trans xh.symm))
      have := flip M (.inl rfl) xw
      omega
    · intro y by' ly
      obtain ⟨h,lh,top⟩ := extreme M ly (.inl rfl) l (insert y G)
      have r : Red (M.L l h) := lh.symm ▸ ly
      obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) (reverseRed M r)
      have ret : Return M G l h w :=
        ⟨r,hw,wl,low,fun z e ↦ top z (Finset.mem_insert_of_mem e)⟩
      obtain ⟨_,_,p⟩ := (test l h w ret).resolve_right fun t ↦ exclusive M mono t.2.1
      exact by'.2 h (unique mono p).symm ((top y (by simp)).resolve_left
        (comparable M ly rfl lh))
  · intro h i high mono
    refine ⟨⟨diff mono,?_⟩,?_⟩
    · intro x xi hx
      have xh : M.L x h = 3 := flip M (.inr rfl) hx
      obtain ⟨l,hl,bot⟩ := extreme M (.inl rfl) (.inr rfl) h (insert x G)
      have r : Red (M.L h l) := .inl hl
      obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) r
      have ret : Return M G l h w :=
        ⟨reverseRed M r,hw,wl,fun y e ↦ bot y (Finset.mem_insert_of_mem e),high⟩
      obtain ⟨wl',_,p⟩ := (test l h w ret).resolve_left fun t ↦ exclusive M mono t.2.1
      have xl := xi.trans (unique mono p)
      have e := (bot x (by simp)).resolve_left fun t ↦ proper _ _ t xl
      have lx : M.L l x = 3 := flip M (.inr rfl) e
      have xw := step M (.inl rfl) xh hw (fun t ↦ proper _ _ t (xl.trans wl'.symm))
      have wx := step M (.inl rfl) wl lx (fun t ↦ proper _ _ t (wl'.trans xl.symm))
      have := flip M (.inl rfl) xw
      omega
    · intro y by' hy
      obtain ⟨l,hl,bot⟩ := extreme M hy (.inr rfl) h (insert y G)
      have r : Red (M.L h l) := hl.symm ▸ hy
      obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) r
      have ret : Return M G l h w :=
        ⟨reverseRed M r,hw,wl,fun z e ↦ bot z (Finset.mem_insert_of_mem e),high⟩
      obtain ⟨_,_,p⟩ := (test l h w ret).resolve_left fun t ↦ exclusive M mono t.2.1
      exact by'.2 l (unique mono p).symm ((bot y (by simp)).resolve_left
        (comparable M hy rfl hl))

include proper in
/-- One fixed colour and direction admit arbitrarily fresh isolated points.
Each finite set of the colour is simultaneously red to such a point, and
all tested points of other colours see it in the opposite blue direction. -/
theorem recurringCut [Nonempty X] :
    ∃ i b, (b = 3 ∨ b = 4) ∧ ∀ F : Finset X, ∃ z ∉ F,
      Isolated M k i b z ∧ Pure M k F z i ∧
      ∀ y ∈ F, k y ≠ i → M.L y z = 7 - b := by
  classical
  let D := Fin 3 × Bool
  let dir (d : D) := if d.2 then 3 else 4
  let good (d : D) (F : Finset X) := ∃ z ∉ F, Isolated M k d.1 (dir d) z ∧
    Pure M k F z d.1 ∧ ∀ y ∈ F, k y ≠ d.1 → M.L y z = 7 - dir d
  suffices ∃ d, ∀ F, good d F by
    obtain ⟨d,a⟩ := this
    exact ⟨d.1,dir d,by unfold dir; split <;> simp,a⟩
  by_contra! no
  choose bad fail using no
  obtain ⟨F,G,tf,fg,_,test,low,high⟩ :=
    colourCuts M proper (Finset.univ.biUnion bad)
  have sub (d) : bad d ⊆ F := fun _ e ↦ tf (Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,e⟩)
  obtain ⟨root⟩ := ‹Nonempty X›
  obtain ⟨l,h,w,r,_⟩ := returns M root (.inl rfl) (.inl rfl) G
  rcases test l h w r with ⟨_,_,p⟩ | ⟨_,_,p⟩
  · let d : D := (k h,true)
    apply fail d
    refine ⟨l,?_,low l _ r.low p,fun y e ↦ p y (sub d e),fun y e n ↦ ?_⟩
    · intro e
      have t := r.low l (fg (sub d e))
      rw [M.L_self] at t
      unfold Red at t
      omega
    · exact (r.low y (fg (sub d e))).resolve_left fun ry ↦ n ((p y (sub d e)).mp ry)
  · let d : D := (k l,false)
    apply fail d
    refine ⟨h,?_,high h _ r.high p,fun y e ↦ p y (sub d e),fun y e n ↦ ?_⟩
    · intro e
      have t := r.high h (fg (sub d e))
      rw [M.L_self] at t
      unfold Red at t
      omega
    · exact (r.high y (fg (sub d e))).resolve_left fun ry ↦ n ((p y (sub d e)).mp ry)

end RACatalog.S0N2.RA79
