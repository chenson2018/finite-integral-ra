/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Returns
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Red edges in recurrent separators for 79₈₃

The main result `catalogBooks` is a necessary condition for representability.
There are infinitely many directed red edges such that every finite selection
has infinitely many common cyclic completers. The edges may share endpoints.

* `finiteSide` uses mixed witnesses to bound the number of points whose
  neighbours in one red direction are confined to a block and a fixed finite set.
* `recurrentEnds` applies this bound to the upper side of a separator and
  forces infinitely many red edges inside the separator.
* `recurrentReturns` obtains such a separator by taking an ultrafilter limit
  of blue return paths. `finiteTest` gives a uniform finite consequence.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra Filter

variable {X : Type*} (M : code.Rep X) {a b : ℕ} {A B : X → Prop}

/-- A block cannot contain both ends of a red edge of the sign
missing at one of its vertices. A blue neighbour of that vertex must
therefore have a contact of either prescribed red sign outside the block. -/
theorem outsideBlock (p : Block M B) {y u : X} (bu : B u)
    (blue : M.L y u = 3 ∨ M.L y u = 4) (ra : Red a) :
    ∃ v, M.L y v = a ∧ ¬ B v ∧ Red (M.L u v) := by
  obtain ⟨d,rd,miss⟩ := p u bu
  have ok : code.cyc a (code.conv d) (M.L y u) = true := by
    rcases blue with e | e <;> rw [e] <;> rcases ra with rfl | rfl <;>
      rcases rd with rfl | rfl <;> decide
  have al : a < code.k := by rcases ra with rfl | rfl <;> decide
  have dl : d < code.k := by rcases rd with rfl | rfl <;> decide
  obtain ⟨v,yv,vu⟩ := M.wit y u a (code.conv d) al (sound.lawful.conv_lt dl) ok
  have uv : M.L u v = d := by
    rw [M.L_conv sound.lawful v u,vu,sound.lawful.conv_conv dl]
  exact ⟨v,yv,fun bv ↦ miss _ bv uv,uv.symm ▸ rd⟩

/-- If one whole signed neighbourhood lies in a block, all the
other points of that block are red neighbours of the same centre. -/
theorem confinedSupport (p : Block M B) {y : X} (ra : Red a)
    (all : ∀ v, M.L y v = a → B v) {u : X} (bu : B u) :
    y = u ∨ Red (M.L y u) := by
  by_contra! h
  have nz := mt (M.eq_zero_iff y u).mp h.1
  have nr := h.2
  unfold Red at nr
  have lt : M.L y u < 5 := M.lt _ _
  obtain ⟨v,e,n,_⟩ := outsideBlock M p bu (by omega : M.L y u = 3 ∨ M.L y u = 4) ra
  exact n (all _ e)

/-- A block can contain whole signed neighbourhoods of at most one
point, even allowing the two signs to differ. -/
theorem confinedCentre (p : Block M B) {x y : X} (ra : Red a) (rb : Red b)
    (mx : ∀ u, M.L x u = a → B u) (my : ∀ u, M.L y u = b → B u) : x = y := by
  by_contra ne
  obtain ⟨u,xu,yu⟩ := bracket M ra (.inl rfl) ne
  obtain ⟨v,yv,n,_⟩ := outsideBlock M p (mx u xu) (.inl yu) rb
  exact n (my _ yv)

/-- Among points with a prescribed signed neighbourhood confined to a
block up to E, the labels to E determine the point, even inside the block. -/
theorem confinedUnique (E : Finset X) (right : Block M B) (ra : Red a)
    {x y : X} (mx : ∀ u, M.L x u = a → u ∈ E ∨ B u)
    (my : ∀ u, M.L y u = a → u ∈ E ∨ B u)
    (agree : ∀ e ∈ E, M.L x e = M.L y e) : x = y := by
  by_contra ne
  obtain ⟨u,xu,yu⟩ := bracket M ra (.inl rfl) ne
  have bu := (mx u xu).resolve_left (fun e ↦ by
    have t := agree u e
    unfold Red at ra
    omega)
  obtain ⟨v,yv,n,r⟩ := outsideBlock M right bu (.inl yu) ra
  have e := (my v yv).resolve_right n
  exact comparable M ra xu ((agree v e).trans yv) r

/-- Only finitely many points can have an entire signed red neighbourhood
contained in a given block up to fixed finite exceptions. -/
theorem finiteSide (E : Finset X)
    (left : ∀ x, A x → ∃ a, Red a ∧ ∀ y, M.L x y = a → y ∈ E ∨ B y)
    (right : Block M B) : Set.Finite {x | A x} := by
  classical
  choose sign red missing using fun x : {x // A x} ↦ left x.val x.property
  let profile (x : {x // A x}) : Fin 5 × (E → Fin 5) :=
    (⟨sign x,by have := red x; unfold Red at this; omega⟩,fun e ↦ ⟨_,M.lt x.val e.val⟩)
  have inj : Function.Injective profile := by
    intro x y eq
    have same : sign x = sign y := congrArg (fun t ↦ t.1.val) eq
    apply Subtype.ext
    exact confinedUnique M E right (red x) (missing x)
      (fun u h ↦ missing y u (h.trans same))
      (fun e he ↦ congrArg (fun t ↦ (t.2 ⟨e,he⟩).val) eq)
  exact Set.finite_coe_iff.mp (Finite.of_injective _ inj)

/-- Finitely many exceptional vertices do not suffice to cover a representation
with two sets free of directed two-step red paths. -/
theorem noCofiniteCover [Nonempty X] (E : Finset X) (cover : ∀ x, x ∉ E → A x ∨ B x)
    (left : Block M A) (right : Block M B) : False := by
  classical
  have small {P Q : X → Prop} (c : ∀ x, x ∉ E → P x ∨ Q x)
      (l : Block M P) (r : Block M Q) :
      Set.Finite {x | P x} := by
    apply finiteSide M E _ r
    intro x hx
    obtain ⟨a,ra,no⟩ := l x hx
    exact ⟨a,ra,fun y e ↦ or_iff_not_imp_left.mpr fun out ↦
      (c y out).resolve_left (fun p ↦ no y p e)⟩
  have u := small cover left right
  have v := small (fun x h ↦ (cover x h).symm) right left
  let F := E ∪ u.toFinset ∪ v.toFinset
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨z,_,hi⟩ := extreme M (Or.inl rfl) (Or.inl rfl) x F
  have mem : z ∈ F := by
    by_cases e : z ∈ E
    · simp [F,e]
    rcases cover z e with l | r
    · simp [F,l]
    · simp [F,r]
  have c := hi z mem
  rw [M.L_self] at c
  unfold Red at c
  omega

variable {L H W : X → Prop} (blue : b = 3 ∨ b = 4)
  (cover : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b)
  (low : Block M L) (high : Block M H)
  (E : Finset X) (edges : ∀ x y, W x → W y → Red (M.L x y) → x ∈ E)
  (acc : ∀ x, L x → ∃ t, L t ∧ M.L x t = b ∧ ∀ e ∈ E, Red (M.L e t))

include blue in
private theorem rev {x y : X} (xy : M.L x y = 7 - b) : M.L y x = b := by
  rw [M.L_conv sound.lawful x y,xy]
  rcases blue with rfl | rfl <;> decide

include cover in
private theorem swapCover (x : X) : H x ∨ L x ∨ W x :=
  (cover x).elim (fun l ↦ Or.inr (.inl l)) (fun p ↦ p.imp_right Or.inr)

include blue cut in
private theorem swapCut (x y : X) (l : L x) (h : H y) : M.L x y ≠ 7 - b :=
  fun e ↦ cut y x h l (rev M blue e)

include blue cover cut edges in
private theorem bound {x y : X} (lx : L x) (wy : W y) (out : y ∉ E)
    (xy : M.L x y = b) (block : Block M L) : ∃ p ∈ E, M.L p x = b := by
  obtain ⟨d,rd,miss⟩ := block x lx
  obtain ⟨z,xz,yz⟩ := mixed M blue xy rd
  obtain ⟨wz,p,wp,px,zp⟩ := sandwich M blue cover cut lx wy
    (fun t wt r ↦ out (edges y t wy wt (reverseRed M r))) xy rd miss xz yz
  exact ⟨p,edges p z wp wz (reverseRed M zp),px⟩

include blue cover cut acc in
private theorem isolatedContact {x : X} (lx : L x) (ra : Red a)
    (miss : ∀ y, L y → M.L x y ≠ a) : ∃ u, W u ∧ u ∉ E ∧ M.L x u = a := by
  obtain ⟨t,lt,xt,all⟩ := acc x lx
  obtain ⟨u,xu,ut⟩ := M.wit x t a b (by unfold Red at ra; change a < 5; omega)
    (by change b < 5; omega) (by
      rw [xt]
      rcases blue with rfl | rfl <;> rcases ra with rfl | rfl <;> decide)
  have wu := ((cover u).resolve_left (fun l ↦ miss u l xu)).resolve_left
    (fun h ↦ cut u t h lt ut)
  refine ⟨u,wu,fun e ↦ ?_,xu⟩
  have r := all u e
  unfold Red at r
  omega

include blue cover cut low high edges acc in
private theorem noForward (x y : X) (lx : L x) (wy : W y) (out : y ∉ E)
    (xy : M.L x y = b) : False := by
  classical
  obtain ⟨d,rd,miss⟩ := low x lx
  obtain ⟨u,wu,ue,xu⟩ := isolatedContact M blue cover cut E acc lx rd miss
  -- A sufficiently high neighbour of x of this same sign cannot lie
  -- in H, since u would precede it and force an upper bound from E.
  obtain ⟨z,xz,top⟩ := extreme M rd blue x (insert u (insert y E))
  have away (e : z ∈ E) : False := by
    have t := top z (by simp [e])
    rw [M.L_self] at t
    unfold Red at t
    omega
  rcases cover z with l | h | w
  · exact miss z l xz
  · have uz := (top u (by simp)).resolve_left (comparable M rd xu xz)
    obtain ⟨p,pe,zp⟩ := bound M (show 7 - b = 3 ∨ 7 - b = 4 by omega)
      (swapCover cover) (swapCut M blue cut) E edges h wu ue (flip M blue uz) high
    have pz := top p (by simp [pe])
    unfold Red at pz
    omega
  · have yz := (top y (by simp)).resolve_left (fun r ↦ out (edges y z wy w r))
    obtain ⟨_,p,wp,_,zp⟩ := sandwich M blue cover cut lx wy
      (fun t wt r ↦ out (edges y t wy wt (reverseRed M r))) xy rd miss xz yz
    exact away (edges z p w wp zp)

include blue cover cut low high edges acc in
private theorem fewUpper :
    Set.Finite {v | H v ∧ ¬ L v ∧ ∃ u, W u ∧ u ∉ E ∧ M.L u v = b} := by
  classical
  apply finiteSide M E _ low
  rintro v ⟨hv,_,u,wu,out,uv⟩
  have dual : 7 - b = 3 ∨ 7 - b = 4 := by omega
  obtain ⟨d,rd,miss⟩ := high v hv
  refine ⟨d,rd,fun t vt ↦ or_iff_not_imp_left.mpr fun te ↦ ?_⟩
  rcases cover t with l | h | w
  · exact l
  · exact (miss t h vt).elim
  -- A low point z with this same red sign must be in L, and must be
  -- blue to t. That would be a forbidden blue exit from L.
  obtain ⟨z,vz,bot⟩ := extreme M rd dual v (insert t (insert u E))
  have lz : L z := by
    rcases cover z with l | h | wz
    · exact l
    · exact (miss z h vz).elim
    · have uz := (bot u (by simp)).resolve_left (fun r ↦ out (edges u z wu wz r))
      obtain ⟨_,p,wp,_,zp⟩ := sandwich M dual (swapCover cover) (swapCut M blue cut) hv wu
        (fun t wt r ↦ out (edges u t wu wt (reverseRed M r))) (flip M blue uv) rd miss vz uz
      have ze := edges z p wz wp zp
      have bad := bot z (by simp [ze])
      rw [M.L_self] at bad
      unfold Red at bad
      omega
  have tz := (bot t (by simp)).resolve_left (comparable M rd vt vz)
  exact (noForward M blue cover cut low high E edges acc z t lz w te (rev M blue tz)).elim

/-- The vertices incident to red edges within W. -/
def Ends (W : X → Prop) := {x | W x ∧ ∃ y, W y ∧ Red (M.L x y)}

include blue cover cut low high in
/-- Suppose a column can be realized over any finite set by a point of L.
If it sees L in the forward blue direction and W in red, then infinitely many
vertices in W are incident to red edges in W. -/
theorem recurrentEnds (f : X → ℕ) (fl : ∀ x, L x → f x = b) (fw : ∀ x, W x → Red (f x))
    (frequent : ∀ F : Finset X, ∃ t, L t ∧ ∀ e ∈ F, M.L e t = f e) :
    (Ends M W).Infinite := by
  classical
  intro finite
  let E := finite.toFinset
  have edges (x y : X) (wx : W x) (wy : W y) (r : Red (M.L x y)) : x ∈ E :=
    finite.mem_toFinset.mpr ⟨wx,y,wy,r⟩
  have acc (x : X) (lx : L x) : ∃ t, L t ∧ M.L x t = b ∧ ∀ e ∈ E, Red (M.L e t) := by
    obtain ⟨t,lt,ht⟩ := frequent (insert x E)
    refine ⟨t,lt,(ht x (by simp)).trans (fl x lx),fun e he ↦ ?_⟩
    rw [ht e (by simp [he])]
    exact fw e (finite.mem_toFinset.mp he).1
  -- There are only finitely many upper points v above an isolated point
  -- of W. Take two realizations of the column agreeing on all such v.
  have small := fewUpper M blue cover cut low high E edges acc
  let T := small.toFinset
  obtain ⟨x,lx,fx⟩ := frequent T
  obtain ⟨y,ly,fy⟩ := frequent (insert x (E ∪ T))
  have xy := (fy x (by simp)).trans (fl x lx)
  -- Put two neighbours of x with the missing sign on either side of y.
  -- The first is isolated in W. The second is one of the finitely many
  -- upper points, but sees x in red and y in blue.
  obtain ⟨d,rd,miss⟩ := low x lx
  obtain ⟨u,xu,uy⟩ := M.wit x y d b (by unfold Red at rd; change d < 5; omega)
    (by change b < 5; omega) (by
      rw [xy]
      rcases blue with rfl | rfl <;> rcases rd with rfl | rfl <;> decide)
  have wu := ((cover u).resolve_left (fun l ↦ miss u l xu)).resolve_left
    (fun h ↦ cut u y h ly uy)
  have out : u ∉ E := by
    intro ue
    have fu := fy u (by simp [ue])
    have ru := fw u wu
    unfold Red at ru
    omega
  obtain ⟨v,xv,yv⟩ := mixed M blue xy rd
  have nl : ¬ L v := fun l ↦ miss v l xv
  have hv : H v := by
    rcases (cover v).resolve_left nl with h | w
    · exact h
    by_cases ve : v ∈ E
    · have rv := fw v w
      have eq := fy v (by simp [ve])
      have vy := flip M blue yv
      unfold Red at rv
      omega
    · exact (noForward M blue cover cut low high E edges acc y v ly w ve yv).elim
  have uv := step M blue uy yv (comparable M rd xu xv)
  have vt : v ∈ T := small.mem_toFinset.mpr ⟨hv,nl,u,wu,out,uv⟩
  have vx := fx v vt
  have vy := fy v (by simp [vt])
  have eq : M.L x v = M.L y v := by
    rw [M.L_conv sound.lawful v x,M.L_conv sound.lawful v y,vx,vy]
  unfold Red at rd
  omega

/-- Each finite selection from P has arbitrarily fresh common red neighbours. -/
def Rich (P : X → Prop) :=
  ∀ F : Finset X, ∃ t ∉ F, ∀ x ∈ F, P x → Red (M.L x t)

/-- The three classes of a limiting return column, oriented so that L can
realize the column over every finite set. -/
structure Frame where
  b : ℕ
  blue : b = 3 ∨ b = 4
  f : X → ℕ
  L : X → Prop
  H : X → Prop
  W : X → Prop
  fl : ∀ x, L x → f x = b
  fh : ∀ x, H x → f x = 7 - b
  fw : ∀ x, W x → Red (f x)
  cover : ∀ x, L x ∨ H x ∨ W x
  cut : ∀ x y, H x → L y → M.L x y ≠ b
  low : Block M L
  high : Block M H
  wall : Block M W
  richL : Rich M L
  richH : Rich M H
  richW : Rich M W
  frequent : ∀ F : Finset X, ∃ t, L t ∧ ∀ e ∈ F, M.L e t = f e

/-- All three classes have common red neighbours. For the two blue classes
these are the corresponding extremes, for the separator they are returns. -/
theorem frameOfReturns [Nonempty X] (l h w : Finset X → X)
    (spec : ∀ F, Return M F (l F) (h F) (w F)) :
    ∃ P : Frame M, ∀ F : Finset X, ∃ D : Finset X, F ⊆ D ∧
      ∀ x ∈ F, M.L x (w D) = P.f x := by
  classical
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  have large (F : Finset X) : ∀ᶠ D in f, F ⊆ D :=
    (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
  have mem (x : X) : ∀ᶠ D in f, x ∈ D :=
    (large {x}).mono fun _ sub ↦ sub (Finset.mem_singleton_self x)
  let label (x : X) (D : Finset X) : Fin 5 := ⟨M.L x (w D),M.lt _ _⟩
  have pick (x : X) : ∃ i : Fin 5, ∀ᶠ D in f, label x D = i :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun D ↦ ⟨label x D,rfl⟩)
  choose c ev using pick
  have eq (x : X) : ∀ᶠ D in f, M.L x (w D) = (c x).val :=
    (ev x).mono fun _ e ↦ congrArg Fin.val e
  let A := fun x ↦ (c x).val = 3
  let B := fun x ↦ (c x).val = 4
  let S : Set X := {x | Red (c x).val}
  have cov (x : X) : A x ∨ B x ∨ x ∈ S := by
    obtain ⟨D,hx,e⟩ := ((mem x).and (eq x)).exists
    have nz : (c x).val ≠ 0 := by
      intro zero
      have same := (M.eq_zero_iff _ _).mp (e.trans zero)
      have top := (spec D).high x hx
      rw [same,flip M (Or.inl rfl) (spec D).up] at top
      unfold Red at top
      omega
    change (c x).val = 3 ∨ (c x).val = 4 ∨ (c x).val = 1 ∨ (c x).val = 2
    omega
  have touchL : ∀ x, A x → ∀ᶠ D in f, Red (M.L x (l D)) := by
    intro x hx
    filter_upwards [mem x,eq x] with D sub e
    rcases (spec D).low x sub with red | back
    · exact red
    by_contra nr
    have a := step M (Or.inl rfl) (e.trans hx) (spec D).down nr
    omega
  have touchH : ∀ x, B x → ∀ᶠ D in f, Red (M.L x (h D)) := by
    intro x hx
    filter_upwards [mem x,eq x] with D sub e
    rcases (spec D).high x sub with red | back
    · exact red
    by_contra nr
    have a := step M (Or.inr rfl) (e.trans hx) (flip M (Or.inl rfl) (spec D).up) nr
    omega
  have touchW (x : X) (hx : x ∈ S) : ∀ᶠ D in f, Red (M.L x (w D)) :=
    (eq x).mono fun D e ↦ by rw [e]; exact hx
  have low := limitBlock M l touchL
  have high := limitBlock M h touchH
  have rwBlock := limitBlock M w touchW
  have rich {P : X → Prop} (t : Finset X → X) (away : ∀ D, t D ∉ D)
      (touch : ∀ x, P x → ∀ᶠ D in f, Red (M.L x (t D))) : Rich M P := by
    intro F
    have all : ∀ᶠ D in f, ∀ x ∈ F, P x → Red (M.L x (t D)) := by
      apply (eventually_all_finset F).mpr
      intro x _
      by_cases hx : P x
      · exact (touch x hx).mono fun _ r _ ↦ r
      · exact Eventually.of_forall fun _ p ↦ (hx p).elim
    obtain ⟨D,sub,r⟩ := ((large F).and all).exists
    exact ⟨t D,fun e ↦ away D (sub e),r⟩
  have rl := rich l (by
    intro D d
    have a := (spec D).low _ d
    rw [M.L_self] at a
    unfold Red at a
    omega) touchL
  have rh := rich h (by
    intro D d
    have a := (spec D).high _ d
    rw [M.L_self] at a
    unfold Red at a
    omega) touchH
  have rs := rich w (by
    intro D d
    have a := (spec D).high _ d
    rw [flip M (Or.inl rfl) (spec D).up] at a
    unfold Red at a
    omega) touchW
  have sep (x y : X) (bx : B x) (ay : A y) (xy : M.L x y = 3) : False := by
    obtain ⟨D,ex,ey⟩ := ((eq x).and (eq y)).exists
    have t := M.cyc x (w D) y
    rw [xy,ex.trans bx,ey.trans ay] at t
    contradiction
  have agree (F : Finset X) : ∀ᶠ D in f, ∀ x ∈ F, M.L x (w D) = (c x).val :=
    (eventually_all_finset F).mpr fun x _ ↦ eq x
  have hit (F : Finset X) : ∃ D : Finset X, F ⊆ D ∧
      ∀ x ∈ F, M.L x (w D) = (c x).val :=
    ((large F).and (agree F)).exists
  obtain ⟨x,y,hx,hy,r⟩ := separator M cov low high sep
  -- A later return cannot itself be in S, since it sees a red pair of S in red.
  have side : ∀ᶠ D in f, A (w D) ∨ B (w D) := by
    filter_upwards [eq x,eq y] with D ex ey
    rcases cov (w D) with l | h | t
    · exact .inl l
    · exact .inr h
    have rx : Red (M.L x (w D)) := by rw [ex]; exact hx
    have ry : Red (M.L y (w D)) := by rw [ey]; exact hy
    have bad (i j : X) (hi : i ∈ S) (hj : j ∈ S) (ij : M.L i j = 1)
        (ri : Red (M.L i (w D))) (rj : Red (M.L j (w D))) : False := by
      have jw := (redTriangle M ij ri rj).1
      have ji : M.L j i = 2 := by rw [M.L_conv sound.lawful i j,ij]; decide
      obtain ⟨d,rd,no⟩ := rwBlock j hj
      rcases rd with rfl | rfl
      · exact no _ t jw
      · exact no _ hi ji
    rcases r with r | r
    · exact (bad x y hx hy r rx ry).elim
    · exact (bad y x hy hx (by rw [M.L_conv sound.lawful x y,r]; decide) ry rx).elim
  have realize {T : X → Prop} (e : ∀ᶠ D in f, T (w D)) (F : Finset X) :
      ∃ t, T t ∧ ∀ x ∈ F, M.L x t = (c x).val := by
    obtain ⟨D,ht,q⟩ := (e.and (agree F)).exists
    exact ⟨w D,ht,q⟩
  by_cases al : ∀ᶠ D in f, A (w D)
  · exact ⟨⟨3,.inl rfl,fun x ↦ (c x).val,A,B,(· ∈ S),fun _ e ↦ e,fun _ e ↦ e,
      fun _ e ↦ e,cov,sep,low,high,rwBlock,rl,rh,rs,realize al⟩,hit⟩
  · have bl : ∀ᶠ D in f, B (w D) := by
      have n : ∀ᶠ D in f, ¬ A (w D) := Ultrafilter.frequently_iff_eventually.mp
        (not_eventually.mp al)
      exact (side.and n).mono fun _ h ↦ h.1.resolve_left h.2
    have revSep : ∀ x y, A x → B y → M.L x y ≠ 4 :=
      fun x y ax by' e ↦ sep y x by' ax (flip M (Or.inr rfl) e)
    exact ⟨⟨4,.inr rfl,fun x ↦ (c x).val,B,A,(· ∈ S),fun _ e ↦ e,fun _ e ↦ e,
      fun _ e ↦ e,swapCover cov,revSep,high,low,rwBlock,rh,rl,rs,realize bl⟩,hit⟩

/-- For *any* choice of returns over finite sets, infinitely many points can
simultaneously be kept red to the return point, in the sense of finite subsets.
Infinitely many are incident to red edges among themselves.
The finite test set may be enlarged arbitrarily. -/
theorem recurrentReturns [Nonempty X] (l h w : Finset X → X)
    (spec : ∀ F, Return M F (l F) (h F) (w F)) :
    ∃ S : Set X, (Ends M (· ∈ S)).Infinite ∧
      ∀ F : Finset X, ∃ D : Finset X, F ⊆ D ∧ ∀ x ∈ F, x ∈ S → Red (M.L x (w D)) := by
  obtain ⟨P,hit⟩ := frameOfReturns M l h w spec
  refine ⟨{x | P.W x},recurrentEnds M P.blue P.cover P.cut P.low P.high P.f P.fl P.fw
    P.frequent,fun F ↦ ?_⟩
  obtain ⟨D,sub,eq⟩ := hit F
  exact ⟨D,sub,fun x hx r ↦ by rw [eq x hx]; exact P.fw x r⟩

private theorem directedEdges {S : Set X} (inf : (Ends M (· ∈ S)).Infinite) :
    {p : X × X | p.1 ∈ S ∧ p.2 ∈ S ∧ M.L p.1 p.2 = 1}.Infinite := by
  intro fin
  apply inf
  apply ((fin.image Prod.fst).union (fin.image Prod.snd)).subset
  rintro x ⟨hx,y,hy,xy⟩
  rcases xy with e | e
  · exact .inl ⟨(x,y),⟨hx,hy,e⟩,rfl⟩
  · have yx : M.L y x = 1 := by rw [M.L_conv sound.lawful x y,e]; decide
    exact .inr ⟨(y,x),⟨hy,hx,yx⟩,rfl⟩

/-- For any prescribed red directions at the root and on the low-high edge,
there is an infinite set of directed red edges, every finite selection of
which has arbitrarily fresh *common* cyclic completers of this return form. -/
theorem anchoredBooks (root : X) (ra : Red a) (rb : Red b) :
    ∃ P : Set (X × X), P.Infinite ∧ (∀ p ∈ P, M.L p.1 p.2 = 1) ∧
      ∀ J : Finset (X × X), ↑J ⊆ P → ∀ F : Finset X, ∃ l h w, Return M F l h w ∧
        M.L root l = a ∧ M.L l h = b ∧ w ∉ F ∧
        ∀ p ∈ J, M.L p.2 w = 1 ∧ M.L w p.1 = 1 := by
  classical
  have : Nonempty X := ⟨root⟩
  choose l h w spec pins using returns M root ra rb
  obtain ⟨S,inf,hit⟩ := recurrentReturns M l h w spec
  refine ⟨_,directedEdges M inf,fun _ t ↦ t.2.2,fun J sub F ↦ ?_⟩
  let G := F ∪ J.image Prod.fst ∪ J.image Prod.snd
  obtain ⟨D,le,red⟩ := hit G
  have inc : F ⊆ D := fun t ht ↦ le (by simp [G,ht])
  have r := spec D
  have small : Return M F (l D) (h D) (w D) :=
    ⟨r.edge,r.up,r.down,fun t ht ↦ r.low t (inc ht),fun t ht ↦ r.high t (inc ht)⟩
  refine ⟨l D,h D,w D,small,(pins D).1,(pins D).2,?_,fun p hp ↦ ?_⟩
  · intro old
    have e := small.high _ old
    rw [flip M (Or.inl rfl) small.up] at e
    unfold Red at e
    omega
  · obtain ⟨hx,hy,xy⟩ := sub hp
    have mx : p.1 ∈ G := Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem Prod.fst hp))
    have my : p.2 ∈ G := Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hp)
    exact redTriangle M xy (red _ mx hx) (red _ my hy)

/-- One finite test set works for all returns, without fixing the root or
any signs. Each return point completes at least n distinct red edges in it. -/
theorem finiteTest [Nonempty X] (n : ℕ) :
    ∃ F : Finset X, ∀ l h w, Return M F l h w →
      ∃ J : Finset (X × X), J.card = n ∧ ∀ p ∈ J, p.1 ∈ F ∧ p.2 ∈ F ∧
        M.L p.1 p.2 = 1 ∧ M.L p.2 w = 1 ∧ M.L w p.1 = 1 := by
  classical
  by_contra none
  push Not at none
  choose l h w spec bad using none
  obtain ⟨S,inf,hit⟩ := recurrentReturns M l h w spec
  obtain ⟨J,sub,size⟩ := (directedEdges M inf).exists_subset_card_eq n
  let G := J.image Prod.fst ∪ J.image Prod.snd
  obtain ⟨D,le,red⟩ := hit G
  obtain ⟨p,hp,fail⟩ := bad D J size
  obtain ⟨hx,hy,xy⟩ := sub hp
  have mx : p.1 ∈ G := Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hp)
  have my : p.2 ∈ G := Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hp)
  have tri := redTriangle M xy (red _ mx hx) (red _ my hy)
  exact fail (le mx) (le my) xy tri.1 tri.2

/-- Infinitely many directed red edges with the finite intersection property
for their sets of cyclic completers, directly on the catalog algebra. -/
theorem catalogBooks {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    ∃ P : Set (X × X), P.Infinite ∧ (∀ p ∈ P, R.L p.1 p.2 = 1) ∧
      ∀ J : Finset (X × X), ↑J ⊆ P →
        Set.Infinite {w | ∀ p ∈ J, R.L p.2 w = 1 ∧ R.L w p.1 = 1} := by
  classical
  obtain ⟨P,inf,d,common⟩ := anchoredBooks (sound.repOfNetwork sat) root (Or.inl rfl) (Or.inl rfl)
  refine ⟨P,inf,d,fun J sub fin ↦ ?_⟩
  obtain ⟨_,_,w,_,_,_,fresh,hit⟩ := common J sub fin.toFinset
  exact fresh (fin.mem_toFinset.mpr hit)

/-- There is no saturated network for the catalog algebra on a nonempty finite base. -/
theorem catalogInfinite {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    Infinite X := by
  obtain ⟨P,inf,_⟩ := catalogBooks sat root
  exact ⟨fun fin ↦ inf (Set.toFinite P)⟩

end RACatalog.S0N2.RA79
