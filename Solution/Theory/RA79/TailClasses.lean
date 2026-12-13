/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.UniversalThin

/-!
# The two red directions above a universal tail in 79₈₃

Let U be a final segment of a signed neighbourhood of a wall point p,
all of whose points lie in L and are red to all H. Above any member of U,
the red direction at any member of U determines whether we are in L or
the wall. Each of these two families is independent. The first has
infinitely many common red neighbours in the wall below all of U.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Frame

variable {X : Type*} {M : code.Rep X} {P : Frame M} {p a : X}

structure Tail (P : Frame M) (p a : X) : Prop where
  wall : P.W p
  red : Red (M.L p a)
  all : ∀ u, M.L p u = M.L p a → M.L a u = 3 → P.Universal u

theorem tailOfFailure (f : ¬ P.HighAvailable) : ∃ p a, Tail P p a := by
  obtain ⟨p,a,w,r,h⟩ := P.universalTail f
  exact ⟨p,a,w,r,h⟩

namespace Tail

variable (t : Tail P p a)

/-- A point of the tail. -/
def On (M : code.Rep X) (p a u : X) := M.L p u = M.L p a ∧ M.L a u = 3

/-- The points above a member of the tail seeing a member in red. -/
def Above (M : code.Rep X) (p a x : X) :=
  (∃ u, On M p a u ∧ Red (M.L u x)) ∧ (∃ v, On M p a v ∧ M.L v x = 3)

include t

theorem universal {u} (h : On M p a u) : P.Universal u := t.all _ h.1 h.2

theorem next (F : Finset X) : ∃ u, On M p a u ∧ u ∉ F ∧
    ∀ x ∈ F, Red (M.L x u) ∨ M.L x u = 3 := by
  classical
  obtain ⟨u,pu,hi⟩ := extreme M t.red (.inl rfl) p (insert a F)
  refine ⟨u,⟨pu,(hi a (by simp)).resolve_left (comparable M t.red rfl pu)⟩,?_,
    fun x m ↦ hi x (Finset.mem_insert_of_mem m)⟩
  intro m
  have := hi _ (Finset.mem_insert_of_mem m)
  rw [M.L_self] at this
  unfold Red at this
  omega

/-- The prescribed orientation out of the wall at p gives high points of H
receiving that same orientation from every member of the tail. -/
theorem high (F : Finset X) : ∃ h, P.forward.H h ∧
    (∀ u, On M p a u → M.L u h = M.L p a) ∧
    ∀ x ∈ F, Red (M.L x h) ∨ M.L x h = 3 := by
  classical
  obtain ⟨d,rd,no⟩ := P.wall _ t.wall
  obtain ⟨E,bound⟩ := P.forward.control rd no
  obtain ⟨h,ph,top⟩ := extreme M rd (.inl rfl) p (E ∪ F)
  have hh := ((bound _ ph).2 fun x m ↦ top _ (Finset.mem_union_left _ m)).1
  refine ⟨h,hh,fun u m ↦ ?_,fun x m ↦ top _ (Finset.mem_union_right _ m)⟩
  have uh := (t.universal m).2 _ hh
  have up := reverseRed M (m.1.symm ▸ t.red : Red (M.L p u))
  have ne : M.L u h ≠ M.L u p := fun e ↦ comparable M up rfl e (ph.symm ▸ rd)
  rw [M.L_conv sound.lawful p u,m.1] at ne
  rcases t.red with e|e <;> rw [e] at ne ⊢
  · exact uh.resolve_right ne
  exact uh.resolve_left ne

theorem below {h} (hh : P.forward.H h) : ∃ y, P.W y ∧ M.L p y = M.L p a ∧
    M.L h y = 3 ∧ ∀ v, On M p a v → M.L y v = 3 := by
  have ph : p ≠ h := by
    rintro rfl
    change P.f p = 4 at hh
    have := P.fw p t.wall
    unfold Red at this
    omega
  obtain ⟨y,py,hy⟩ := bracket M t.red (.inl rfl) ph
  obtain ⟨u,m,_⟩ := t.next ∅
  have nl : ¬ P.forward.L y := fun l ↦ P.forward.cut _ _ hh l hy
  have wy := ((P.forward.cover y).resolve_left nl).resolve_left
    (fun z ↦ P.missed (t.universal m) (m.1.symm ▸ t.red : Red (M.L p u)) _ z
      (py.trans m.1.symm))
  refine ⟨y,wy,py,hy,fun v n ↦ ?_⟩
  have nz : M.L y v ≠ 0 := fun e ↦ nl (((M.eq_zero_iff _ _).mp e).symm ▸ (t.universal n).1)
  have nr := comparable M t.red py n.1
  have n4 : M.L y v ≠ 4 := fun e ↦ nl (t.all _ py (step M (.inl rfl) n.2
    (flip M (.inr rfl) e) (comparable M t.red rfl py))).1
  have bound : M.L y v < 5 := M.lt _ _
  unfold Red at nr
  omega

theorem lower {u v x} (mu : On M p a u) (mv : On M p a v)
    (vx : M.L v x = 3) (ux : M.L u x = M.L p a) : P.forward.L x := by
  classical
  apply (P.forward.cover x).resolve_right
  rintro (hx | wx)
  · have := (t.universal mv).2 x hx
    unfold Red at this
    omega
  obtain ⟨h,hh,s,top⟩ := t.high {x}
  obtain ⟨y,wy,py,hy,early⟩ := t.below hh
  have xh := (top x (by simp)).resolve_left (comparable M t.red ux (s _ mu))
  have xy := diagonal M (.inl rfl) xh hy (early _ mv) vx
  have xu := reverseRed M (ux.symm ▸ t.red : Red (M.L u x))
  have e := P.universalSign wx (t.universal mu) xu wy xy
  obtain ⟨d,rd,no⟩ := P.wall y wy
  have np := no p t.wall
  have nx := no x wx
  rw [M.L_conv sound.lawful p y,py] at np
  rw [M.L_conv sound.lawful x y,e,M.L_conv sound.lawful u x,ux] at nx
  rcases t.red with f|f <;> rcases rd with rfl|rfl <;> rw [f] at np nx <;> contradiction

theorem supply {u} (_mu : On M p a u) {d} (rd : Red d) (F : Finset X) :
    ∃ x ∉ F, M.L u x = d ∧ ∃ v, On M p a v ∧ M.L v x = 3 := by
  classical
  obtain ⟨v,mv,out,top⟩ := t.next (insert u F)
  have ne : u ≠ v := fun e ↦ out (by simp [e])
  obtain ⟨x,ux,vx⟩ := bracket M rd (.inl rfl) ne
  refine ⟨x,?_,ux,v,mv,vx⟩
  intro m
  have := top _ (Finset.mem_insert_of_mem m)
  have := flip M (.inl rfl) vx
  unfold Red at *
  omega

theorem split {u v x} (mu : On M p a u) (mv : On M p a v)
    (vx : M.L v x = 3) (r : Red (M.L u x)) :
    (P.forward.L x ∧ M.L u x = M.L p a) ∨ (P.W x ∧ M.L x u = M.L p a) := by
  by_cases e : M.L u x = M.L p a
  · exact .inl ⟨t.lower mu mv vx e,e⟩
  obtain ⟨y,_,uy,w,mw,wy⟩ := t.supply mu t.red ∅
  obtain ⟨d,rd,miss⟩ := P.forward.low u (t.universal mu).1
  have a := miss y (t.lower mu mw wy uy)
  have nl : ¬ P.forward.L x := by
    intro l
    have := miss x l
    have := t.red
    unfold Red at *
    omega
  refine .inr ⟨((P.forward.cover x).resolve_left nl).resolve_left ?_,?_⟩
  · intro h
    have := (t.universal mv).2 x h
    unfold Red at this
    omega
  rw [M.L_conv sound.lawful u x]
  rcases t.red with f|f <;> rcases r with g|g <;> rw [g,f] at e ⊢ <;> first | rfl | contradiction

omit t in
private theorem independent {A : X → Prop} (b : Block M A) {d : ℕ} (rd : Red d)
    {x y} (ax : A x) (ay : A y)
    (ex : ∃ u, A u ∧ M.L u x = d) (ey : ∃ v, A v ∧ M.L v y = d) :
    ¬ Red (M.L x y) := by
  obtain ⟨u,au,ux⟩ := ex
  obtain ⟨v,av,vy⟩ := ey
  obtain ⟨i,ri,mi⟩ := b x ax
  obtain ⟨j,rj,mj⟩ := b y ay
  have a := mi _ au
  have c := mj _ av
  rw [M.L_conv sound.lawful u x,ux] at a
  rw [M.L_conv sound.lawful v y,vy] at c
  have e := mi _ ay
  have f := mj _ ax
  rw [M.L_conv sound.lawful x y] at f
  intro r
  have ij : i = j := by
    have ne : i ≠ j → code.conv d = i ∨ code.conv d = j := by
      have h : Red (code.conv d) := by rcases rd with rfl|rfl <;> unfold Red <;> decide
      unfold Red at *
      omega
    exact Classical.byContradiction fun n ↦ (ne n).elim a c
  subst j
  rcases ri with rfl|rfl <;> rcases r with h|h <;> rw [h] at e f <;> contradiction

theorem lowLabel {x} (b : Above M p a x) (l : P.forward.L x) :
    ∃ u, On M p a u ∧ M.L u x = M.L p a := by
  obtain ⟨⟨u,mu,r⟩,v,mv,vx⟩ := b
  rcases t.split mu mv vx r with h|h
  · exact ⟨u,mu,h.2⟩
  have := P.fw _ h.1
  change P.f x = 3 at l
  unfold Red at this
  omega

theorem wallLabel {x} (b : Above M p a x) (w : P.W x) :
    ∃ u, On M p a u ∧ M.L x u = M.L p a := by
  obtain ⟨⟨u,mu,r⟩,v,mv,vx⟩ := b
  rcases t.split mu mv vx r with h|h
  · have := P.fw _ w
    have : P.f x = 3 := h.1
    unfold Red at *
    omega
  exact ⟨u,mu,h.2⟩

theorem lowIndependent : Independent M (fun x ↦ Above M p a x ∧ P.forward.L x) := by
  have aux {x} (b : Above M p a x ∧ P.forward.L x) :
      ∃ u, P.forward.L u ∧ M.L u x = M.L p a := by
    obtain ⟨u,m,e⟩ := t.lowLabel b.1 b.2
    exact ⟨u,(t.universal m).1,e⟩
  exact fun _ _ b c ↦ independent P.forward.low t.red b.2 c.2 (aux b) (aux c)

theorem wallIndependent : Independent M (fun x ↦ Above M p a x ∧ P.W x) := by
  rintro x y ⟨b,w⟩ ⟨c,z⟩ r
  obtain ⟨u,mu,xu⟩ := t.wallLabel b w
  obtain ⟨v,mv,yv⟩ := t.wallLabel c z
  have e := (P.universalSign w (t.universal mu) (xu.symm ▸ t.red : Red (M.L x u)) z r).trans xu
  have f := (P.universalSign z (t.universal mv) (yv.symm ▸ t.red : Red (M.L y v)) w
    (reverseRed M r)).trans yv
  rw [M.L_conv sound.lawful x y,e] at f
  rcases t.red with d|d <;> rw [d] at f <;> contradiction

/-- Both independent sets are infinite even after fixing the red endpoint. -/
theorem infiniteParts {u} (m : On M p a u) :
    Set.Infinite {x | Above M p a x ∧ P.forward.L x ∧ M.L u x = M.L p a} ∧
    Set.Infinite {x | Above M p a x ∧ P.W x ∧ M.L x u = M.L p a} := by
  classical
  constructor
  · intro f
    obtain ⟨x,o,e,v,mv,vx⟩ := t.supply m t.red f.toFinset
    exact o (f.mem_toFinset.mpr ⟨⟨⟨u,m,e.symm ▸ t.red⟩,v,mv,vx⟩,t.lower m mv vx e,e⟩)
  intro f
  obtain ⟨x,o,e,v,mv,vx⟩ := t.supply m (reverseRed M t.red) f.toFinset
  have r : Red (M.L u x) := e.symm ▸ reverseRed M t.red
  refine o (f.mem_toFinset.mpr ⟨⟨⟨u,m,r⟩,v,mv,vx⟩,(t.split m mv vx r).resolve_left ?_⟩)
  intro h
  rw [e,M.L_conv sound.lawful p a] at h
  have z := h.2
  rcases t.red with d|d <;> rw [d] at z <;> contradiction

omit t in
/-- Upper points receiving the same red sign from the entire tail. -/
def Top (P : Frame M) (p a h : X) :=
  P.forward.H h ∧ ∀ u, On M p a u → M.L u h = M.L p a

omit t in
/-- Wall points above at least one of these upper points. -/
def Under (P : Frame M) (p a y : X) :=
  P.W y ∧ M.L p y = M.L p a ∧ (∀ u, On M p a u → M.L y u = 3) ∧
    ∃ h, Top P p a h ∧ M.L h y = 3

theorem infiniteTop : Set.Infinite {h | Top P p a h} := by
  classical
  intro f
  obtain ⟨h,hh,m,k⟩ := t.high f.toFinset
  have := k _ (f.mem_toFinset.mpr ⟨hh,m⟩)
  rw [M.L_self] at this
  unfold Red at this
  omega

theorem infiniteUnder : Set.Infinite {y | Under P p a y} := by
  classical
  intro f
  obtain ⟨h,hh,s,top⟩ := t.high f.toFinset
  obtain ⟨y,wy,py,hy,early⟩ := t.below hh
  have := top y (f.mem_toFinset.mpr ⟨wy,py,early,h,⟨hh,s⟩,hy⟩)
  have := flip M (.inl rfl) hy
  unfold Red at *
  omega

theorem lowTop {x h} (b : Above M p a x) (l : P.forward.L x)
    (z : Top P p a h) : M.L x h = 3 := by
  obtain ⟨u,mu,ux⟩ := t.lowLabel b l
  have nr := comparable M t.red ux (z.2 _ mu)
  have n4 : M.L x h ≠ 4 := fun e ↦ P.forward.cut _ _ z.1 l (flip M (.inr rfl) e)
  have nz : M.L x h ≠ 0 := by
    intro e
    have eq := (M.eq_zero_iff _ _).mp e
    have q : P.f h = 4 := z.1
    change P.f x = 3 at l
    rw [eq,q] at l
    contradiction
  have bound : M.L x h < 5 := M.lt _ _
  unfold Red at nr
  omega

/-- All points of the lower part see all of the chosen wall points in red. -/
theorem common {x y} (b : Above M p a x) (l : P.forward.L x)
    (z : Under P p a y) : Red (M.L x y) := by
  obtain ⟨v,mv,vx⟩ := b.2
  obtain ⟨_,_,early,h,top,hy⟩ := z
  exact diagonal M (.inl rfl) (t.lowTop b l top) hy (early _ mv) vx

/-- Two simultaneous complete red bicliques. Each lower endpoint x has
a predecessor v on the tail, while each y on the wall has a predecessor h
in the upper part. The remaining blue comparisons hold for every pair. -/
theorem twoBicliques :
    ∃ U B H Y : X → Prop, Set.Infinite {u | U u} ∧ Set.Infinite {x | B x} ∧
      Set.Infinite {h | H h} ∧ Set.Infinite {y | Y y} ∧
      Independent M U ∧ Independent M B ∧ Independent M H ∧ Independent M Y ∧
      (∀ u, U u → P.forward.L u ∧ ∀ h, H h → M.L u h = M.L p a) ∧
      (∀ x, B x → P.forward.L x ∧ (∃ v, U v ∧ M.L v x = 3) ∧
        (∀ h, H h → M.L x h = 3) ∧ ∀ y, Y y → Red (M.L x y)) ∧
      (∀ h, H h → P.forward.H h) ∧
      (∀ y, Y y → P.W y ∧ (∃ h, H h ∧ M.L h y = 3) ∧ ∀ v, U v → M.L y v = 3) ∧
      ∀ u, U u → Set.Infinite {x | B x ∧ M.L u x = M.L p a} := by
  classical
  obtain ⟨v,mv,_⟩ := t.next ∅
  refine ⟨On M p a,fun x ↦ Above M p a x ∧ P.forward.L x,Top P p a,Under P p a,
    ?_,?_,
    t.infiniteTop,t.infiniteUnder,?_,t.lowIndependent,?_,?_,
    fun u m ↦ ⟨(t.universal m).1,fun _ z ↦ z.2 _ m⟩,
    fun _ b ↦ ⟨b.2,b.1.2,fun _ z ↦ t.lowTop b.1 b.2 z,fun _ z ↦ t.common b.1 b.2 z⟩,
    fun _ z ↦ z.1,fun _ z ↦ ⟨z.1,z.2.2.2,z.2.2.1⟩,
    ?_⟩
  · intro f
    obtain ⟨u,m,o,_⟩ := t.next f.toFinset
    exact o (f.mem_toFinset.mpr m)
  · apply (t.infiniteParts mv).1.mono
    exact fun _ e ↦ ⟨e.1,e.2.1⟩
  · exact fun _ _ a b ↦ comparable M t.red a.1 b.1
  · exact fun _ _ a b ↦ comparable M t.red (a.2 _ mv) (b.2 _ mv)
  · exact fun _ _ a b ↦ comparable M t.red a.2.1 b.2.1
  · intro u m
    apply (t.infiniteParts m).1.mono
    exact fun _ e ↦ ⟨⟨e.1,e.2.1⟩,e.2.2⟩

/-- Any point above a member of the tail is below a later member. -/
theorem later {v x} (m : On M p a v) (vx : M.L v x = 3) :
    ∃ w, On M p a w ∧ M.L x w = 3 ∧ M.L v w = 3 := by
  have ne : p ≠ x := by
    rintro rfl
    have pv := flip M (.inl rfl) vx
    have := t.red
    have := m.1
    unfold Red at *
    omega
  obtain ⟨w,pw,xw⟩ := bracket M t.red (.inl rfl) ne
  have vw := step M (.inl rfl) vx xw (comparable M t.red m.1 pw)
  exact ⟨w,⟨pw,step M (.inl rfl) m.2 vw (comparable M t.red rfl pw)⟩,xw,vw⟩

/-- Every signed neighbourhood, even at an external point, meets
blue intervals arbitrarily late along the tail. -/
theorem between (q : X) {d : ℕ} (rd : Red d) {v} (mv : On M p a v) :
    ∃ w x z, On M p a w ∧ On M p a z ∧ M.L v w = 3 ∧ M.L w z = 3 ∧
      M.L w x = 3 ∧ M.L x z = 3 ∧ M.L q x = d := by
  classical
  obtain ⟨w,mw,out,k⟩ := t.next {q,v}
  have vw := (k v (by simp)).resolve_left (comparable M t.red mv.1 mw.1)
  obtain ⟨x,qx,wx⟩ := bracket M rd (.inl rfl) (show q ≠ w from fun e ↦ out (by simp [e]))
  obtain ⟨z,mz,xz,wz⟩ := t.later mw wx
  exact ⟨w,x,z,mw,mz,vw,wz,wx,xz,qx⟩

/-- At a fixed member of the tail, the two prescribed signs yield
the respective lower and wall points between later members. -/
theorem interleave {u v} (mu : On M p a u) (mv : On M p a v) :
    ∃ w x z y s, On M p a w ∧ On M p a z ∧ On M p a s ∧
      M.L v w = 3 ∧ M.L w x = 3 ∧ M.L x z = 3 ∧ M.L z y = 3 ∧ M.L y s = 3 ∧
      P.forward.L x ∧ M.L u x = M.L p a ∧ P.W y ∧ M.L y u = M.L p a := by
  obtain ⟨w,x,z,mw,mz,vw,_,wx,xz,ux⟩ := t.between u t.red mv
  have ne : u ≠ z := by
    rintro rfl
    have := flip M (.inl rfl) xz
    have := t.red
    unfold Red at *
    omega
  obtain ⟨y,uy,zy⟩ := bracket M (reverseRed M t.red) (.inl rfl) ne
  obtain ⟨s,ms,ys,_⟩ := t.later mz zy
  have r : Red (M.L u y) := uy.symm ▸ reverseRed M t.red
  refine ⟨w,x,z,y,s,mw,mz,ms,vw,wx,xz,zy,ys,t.lower mu mw wx ux,ux,
    (t.split mu mz zy r).resolve_left ?_⟩
  intro h
  have e := h.2
  rw [uy,M.L_conv sound.lawful p a] at e
  rcases t.red with d|d <;> rw [d] at e <;> contradiction

end Tail

end RACatalog.S0N2.RA79.Frame
