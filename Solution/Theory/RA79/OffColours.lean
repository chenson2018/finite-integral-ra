/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OffPoint
public import Solution.Theory.RA79.Extremes
import Solution.Theory.RA79.Aligned

/-! # Return colours with one exceptional vertex -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OffPoint

variable {X : Type*} {M : code.Rep X} {e : X} {k : X → Fin 3}
  (proper : OffPoint M e k)

/-- On a sufficiently large test the return uses only two colours. -/
def Two (M : code.Rep X) (e : X) (k : X → Fin 3) :=
  ∃ G : Finset X, e ∈ G ∧ ∀ l h w, Return M G l h w → k w = k h ∨ k w = k l

include proper in
theorem colourTest (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ z i, (∀ y ∈ G, y ≠ e → k y = i → Red (M.L y z)) →
      ∀ x ∈ F, x ≠ e → Red (M.L x z) → k x = i := by
  classical
  have pick (x : X) (i : Fin 3) :
      ∃ u v, x ≠ e → k x ≠ i →
        u ≠ e ∧ v ≠ e ∧ k u = i ∧ k v = i ∧ M.L x u = 1 ∧ M.L x v = 2 := by
    by_cases m : x ≠ e ∧ k x ≠ i
    · obtain ⟨u,ou,cu,xu⟩ := proper.signed m.1 m.2 (.inl rfl)
      obtain ⟨v,ov,cv,xv⟩ := proper.signed m.1 m.2 (.inr rfl)
      exact ⟨u,v,fun _ _ ↦ ⟨ou,ov,cu,cv,xu,xv⟩⟩
    exact ⟨x,x,fun o n ↦ (m ⟨o,n⟩).elim⟩
  choose u v h using pick
  let G (x) := Finset.univ.image (u x) ∪ Finset.univ.image (v x)
  refine ⟨F ∪ F.biUnion G,Finset.subset_union_left,fun z i all x fx ox r ↦ ?_⟩
  by_contra ne
  obtain ⟨ou,ov,cu,cv,xu,xv⟩ := h x i ox ne
  have inc {y} (gy : y ∈ G x) : y ∈ F ∪ F.biUnion G :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,fx,gy⟩)
  rcases r with a | a
  · exact comparable M (.inl rfl) xu a
      (all _ (inc (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) ou cu)
  · exact comparable M (.inr rfl) xv a
      (all _ (inc (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) ov cv)

include proper in
/-- A return middle misses an ordinary point of each colour. Otherwise
its limiting wall would contain no ordinary red edge. -/
theorem middleMisses :
    ∃ G : Finset X, ∀ l h w, Return M G l h w →
      ∀ i, ∃ x ∈ G, x ≠ e ∧ k x = i ∧ ¬ Red (M.L x w) := by
  classical
  have : Nonempty X := ⟨e⟩
  by_contra! no
  choose l h w ret i all using no
  obtain ⟨P,hit⟩ := frameOfReturns M l h w ret
  obtain ⟨x,y,wx,wy,ox,oy,r⟩ := separatorAway M P.forward.cover P.forward.low
    P.forward.high P.forward.cut e
  obtain ⟨G,sub,test⟩ := proper.colourTest {x,y}
  obtain ⟨D,gd,eq⟩ := hit G
  have mono := test (w D) (i D) fun z hz ↦ all D z (gd hz)
  have a : x ∈ ({x,y} : Finset X) := by simp
  have b : y ∈ ({x,y} : Finset X) := by simp
  exact proper ox oy r ((mono x a ox (by rw [eq x (sub a)]; exact P.fw x wx)).trans
    (mono y b oy (by rw [eq y (sub b)]; exact P.fw y wy)).symm)

theorem extreme_ne {G : Finset X} {b : ℕ} {x : X} (mem : e ∈ G)
    (blue : b = 3 ∨ b = 4) (s : Extreme M G b x) : x ≠ e := by
  rintro rfl
  have := s x mem
  rw [M.L_self] at this
  unfold Red at this
  omega

theorem return_ne {G : Finset X} {l h w : X} (mem : e ∈ G) (r : Return M G l h w) :
    l ≠ e ∧ h ≠ e ∧ w ≠ e := by
  refine ⟨extreme_ne mem (.inr rfl) r.low,extreme_ne mem (.inl rfl) r.high,?_⟩
  rintro rfl
  have t := r.high w mem
  rw [flip M (.inl rfl) r.up] at t
  unfold Red at t
  omega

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

variable (two : Two M e k)
include proper two in
/-- Include every requested point in the large test, and only ordinary
points in the colour test. -/
theorem returnColours (T : Finset X) :
    ∃ F G : Finset X, (∀ ⦃x⦄, x ∈ T → x ≠ e → x ∈ F) ∧ T ⊆ G ∧
      (∀ ⦃x⦄, x ∈ F → x ≠ e) ∧ e ∈ G ∧ F ⊆ G ∧ (∀ i, ∃ x ∈ F, k x = i) ∧
      ∀ l h w, Return M G l h w →
        (k w = k h ∧ Mixed M k F h ∧ Pure M k F l (k h)) ∨
        (k w = k l ∧ Mixed M k F l ∧ Pure M k F h (k l)) := by
  classical
  obtain ⟨A,miss⟩ := proper.middleMisses
  obtain ⟨B,eb,pair⟩ := two
  let F := (T ∪ A).erase e
  obtain ⟨D,sub,test⟩ := proper.colourTest (T ∪ A)
  let G := D ∪ B
  have mem : e ∈ G := Finset.mem_union_right _ eb
  have fd : F ⊆ D := (Finset.erase_subset _ _).trans sub
  have fg : F ⊆ G := fd.trans Finset.subset_union_left
  have tg : T ∪ A ⊆ G := sub.trans Finset.subset_union_left
  have ord {x} (fx : x ∈ F) : x ≠ e := (Finset.mem_erase.mp fx).1
  refine ⟨F,G,fun _ m o ↦ Finset.mem_erase.mpr ⟨o,Finset.mem_union_left _ m⟩,
    Finset.subset_union_left.trans tg,fun _ ↦ ord,mem,fg,?_,fun l h w r ↦ ?_⟩
  · obtain ⟨l,h,w,r,_⟩ := returns M e (.inl rfl) (.inl rfl) A
    intro i
    obtain ⟨x,hx,o,t,_⟩ := miss l h w r i
    exact ⟨x,Finset.mem_erase.mpr ⟨o,Finset.mem_union_right _ hx⟩,t⟩
  have restrict {C} (inc : C ⊆ G) : Return M C l h w :=
    ⟨r.edge,r.up,r.down,fun x m ↦ r.low x (inc m),fun x m ↦ r.high x (inc m)⟩
  obtain ⟨ol,oh,ow⟩ := return_ne mem r
  have split (a b : X) (oa : a ≠ e) (eq : k w = k a)
      (cover : ∀ x ∈ D, ¬ Red (M.L x w) → Red (M.L x a) ∨ Red (M.L x b)) :
      Mixed M k F a ∧ Pure M k F b (k a) := by
    have all (x) (dx : x ∈ D) (ox : x ≠ e) (u : k x = k a) : Red (M.L x b) :=
      (cover x dx (fun t ↦ proper ox ow t (u.trans eq.symm))).resolve_left
        (fun t ↦ proper ox oa t u)
    have mono (x) (fx : x ∈ F) :=
      test b (k a) all x (Finset.mem_erase.mp fx).2 (ord fx)
    refine ⟨fun i ne ↦ ?_,fun x fx ↦ ⟨mono x fx,all x (fd fx) (ord fx)⟩⟩
    obtain ⟨x,ax,ox,xi,nr⟩ := miss l h w (restrict (Finset.subset_union_right.trans tg)) i
    have fx : x ∈ F := Finset.mem_erase.mpr ⟨ox,Finset.mem_union_right _ ax⟩
    exact ⟨x,fx,xi,(cover x (fd fx) nr).resolve_right fun t ↦ ne (xi.symm.trans (mono x fx t))⟩
  rcases pair l h w (restrict Finset.subset_union_right) with eq | eq
  · exact .inl ⟨eq,split h l oh eq fun _ m n ↦
      (covers r (Finset.mem_union_left _ m) n).symm⟩
  · exact .inr ⟨eq,split l h ol eq fun _ m n ↦
      covers r (Finset.mem_union_left _ m) n⟩

def Barrier (M : code.Rep X) (e : X) (k : X → Fin 3) (i : Fin 3) (b : ℕ) (x : X) :=
  k x ≠ i ∧ x ≠ e ∧ ∀ y, y ≠ e → k y = i → M.L x y ≠ b

def Isolated (M : code.Rep X) (e : X) (k : X → Fin 3) (i : Fin 3) (b : ℕ) (x : X) :=
  Barrier M e k i b x ∧ ∀ y, Barrier M e k i b y → ¬ Red (M.L x y)

include proper two in
/-- The test sets of `returnColours` also force global restrictions on blue
directions. A low point seeing just colour i in red has no blue exit into i.
Dually a high point seeing just i in red has no blue entrance from i. -/
theorem colourCuts (T : Finset X) :
    ∃ F G : Finset X, (∀ ⦃x⦄, x ∈ T → x ≠ e → x ∈ F) ∧ T ⊆ G ∧
      (∀ ⦃x⦄, x ∈ F → x ≠ e) ∧ e ∈ G ∧ F ⊆ G ∧ (∀ i, ∃ x ∈ F, k x = i) ∧
      (∀ l h w, Return M G l h w →
        (k w = k h ∧ Mixed M k F h ∧ Pure M k F l (k h)) ∨
        (k w = k l ∧ Mixed M k F l ∧ Pure M k F h (k l))) ∧
      (∀ l i, (∀ y ∈ G, Red (M.L y l) ∨ M.L y l = 4) → Pure M k F l i →
        Isolated M e k i 3 l) ∧
      (∀ h i, (∀ y ∈ G, Red (M.L y h) ∨ M.L y h = 3) → Pure M k F h i →
        Isolated M e k i 4 h) := by
  classical
  obtain ⟨F,G,tf,tg,ord,mem,fg,full,test⟩ := returnColours proper two T
  have unique {z i j} (a : Pure M k F z i) (b : Pure M k F z j) : i = j := by
    obtain ⟨y,fy,yi⟩ := full i
    exact yi.symm.trans ((b y fy).mp ((a y fy).mpr yi))
  have diff {z i} (o : z ≠ e) (p : Pure M k F z i) : k z ≠ i := by
    obtain ⟨y,fy,yi⟩ := full i
    exact fun e ↦ proper (ord fy) o ((p y fy).mpr yi) (yi.trans e.symm)
  refine ⟨F,G,tf,tg,ord,mem,fg,full,test,?_,?_⟩
  · intro l i low mono
    have o := extreme_ne mem (.inr rfl) low
    refine ⟨⟨diff o mono,o,?_⟩,?_⟩
    · intro x ox xi lx
      obtain ⟨h,lh,top⟩ := extreme M (.inl rfl) (.inl rfl) l (insert x G)
      have r : Red (M.L l h) := .inl lh
      obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) (reverseRed M r)
      have ret : Return M G l h w :=
        ⟨r,hw,wl,low,fun y e ↦ top y (Finset.mem_insert_of_mem e)⟩
      obtain ⟨_,oh,ow⟩ := return_ne mem ret
      obtain ⟨wh,_,p⟩ := (test l h w ret).resolve_right fun t ↦ exclusive M mono t.2.1
      have xh := xi.trans (unique mono p)
      have e := (top x (by simp)).resolve_left fun t ↦ proper ox oh t xh
      have xw := step M (.inl rfl) e hw (fun t ↦ proper ox ow t (xh.trans wh.symm))
      have diag := step M (.inl rfl) wl lx (fun t ↦ proper ow ox t (wh.trans xh.symm))
      have := flip M (.inl rfl) xw
      omega
    · intro y by' ly
      obtain ⟨h,lh,top⟩ := extreme M ly (.inl rfl) l (insert y G)
      have r : Red (M.L l h) := lh.symm ▸ ly
      obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) (reverseRed M r)
      have ret : Return M G l h w :=
        ⟨r,hw,wl,low,fun z e ↦ top z (Finset.mem_insert_of_mem e)⟩
      obtain ⟨_,_,p⟩ := (test l h w ret).resolve_right fun t ↦ exclusive M mono t.2.1
      exact by'.2.2 h (return_ne mem ret).2.1 (unique mono p).symm ((top y (by simp)).resolve_left
        (comparable M ly rfl lh))
  · intro h i high mono
    have o := extreme_ne mem (.inl rfl) high
    refine ⟨⟨diff o mono,o,?_⟩,?_⟩
    · intro x ox xi hx
      have xh : M.L x h = 3 := flip M (.inr rfl) hx
      obtain ⟨l,hl,bot⟩ := extreme M (.inl rfl) (.inr rfl) h (insert x G)
      have r : Red (M.L h l) := .inl hl
      obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) r
      have ret : Return M G l h w :=
        ⟨reverseRed M r,hw,wl,fun y e ↦ bot y (Finset.mem_insert_of_mem e),high⟩
      obtain ⟨ol,_,ow⟩ := return_ne mem ret
      obtain ⟨wl',_,p⟩ := (test l h w ret).resolve_left fun t ↦ exclusive M mono t.2.1
      have xl := xi.trans (unique mono p)
      have e := (bot x (by simp)).resolve_left fun t ↦ proper ox ol t xl
      have lx : M.L l x = 3 := flip M (.inr rfl) e
      have xw := step M (.inl rfl) xh hw (fun t ↦ proper ox ow t (xl.trans wl'.symm))
      have wx := step M (.inl rfl) wl lx (fun t ↦ proper ow ox t (wl'.trans xl.symm))
      have := flip M (.inl rfl) xw
      omega
    · intro y by' hy
      obtain ⟨l,hl,bot⟩ := extreme M hy (.inr rfl) h (insert y G)
      have r : Red (M.L h l) := hl.symm ▸ hy
      obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) r
      have ret : Return M G l h w :=
        ⟨reverseRed M r,hw,wl,fun z e ↦ bot z (Finset.mem_insert_of_mem e),high⟩
      obtain ⟨_,_,p⟩ := (test l h w ret).resolve_left fun t ↦ exclusive M mono t.2.1
      exact by'.2.2 l (return_ne mem ret).1 (unique mono p).symm ((bot y (by simp)).resolve_left
        (comparable M hy rfl hl))

end RACatalog.S0N2.RA79.OffPoint
