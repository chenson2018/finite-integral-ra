/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Star

/-!
# Overlaps in covers of a representation of 79₈₃ by three blocks

If two blocks both miss the same sign at a common point, that whole
signed neighbourhood lies in the third block. This can happen at most
once per pair. In particular no red edge can belong to two blocks.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X) {A B C : X → Prop}

/-- All neighbours in some red direction lie in C. -/
def Confined (C : X → Prop) (x : X) :=
  ∃ a, Red a ∧ ∀ y, M.L x y = a → C y

theorem oneCentre (c : Block M C) : Set.Subsingleton {x | Confined M C x} := by
  rintro x ⟨a,ra,mx⟩ y ⟨b,rb,my⟩
  exact confinedCentre M c ra rb mx my

private theorem forcedSign {x y : X} (a : Block M A) (ax : A x) (ay : A y)
    {b : ℕ} (rb : Red b) (xy : M.L x y ≠ b) (r : Red (M.L x y)) :
    ∀ z, A z → M.L x z ≠ b := by
  obtain ⟨d,rd,h⟩ := a x ax
  have := h y ay
  unfold Red at *
  rwa [show b = d by omega]

variable (cover : ∀ x, A x ∨ B x ∨ C x) (a : Block M A) (b : Block M B) (c : Block M C)

include cover a b in
private theorem overlapCentre {x y : X} (ax : A x) (bx : B x) (ay : A y) (by' : B y)
    (r : Red (M.L x y)) : Confined M C x := by
  have rp : Red (M.L y x) := reverseRed M r
  have ne : M.L x y ≠ M.L y x := by
    rw [M.L_conv sound.lawful x y]
    rcases r with e | e <;> rw [e] <;> decide
  refine ⟨_,rp,fun z xz ↦ ?_⟩
  exact ((cover z).resolve_left (fun az ↦ forcedSign M a ax ay rp ne r z az xz)).resolve_left
    (fun bz ↦ forcedSign M b bx by' rp ne r z bz xz)

include cover a b c in
theorem independentOverlap : Independent M (fun x ↦ A x ∧ B x) := by
  rintro x y ⟨ax,bx⟩ ⟨ay,by'⟩ r
  have same : x = y := oneCentre M c
    (overlapCentre M cover a b ax bx ay by' r)
    (overlapCentre M cover a b ay by' ax bx (reverseRed M r))
  rw [same,M.L_self] at r
  exact (by unfold Red; decide : ¬ Red 0) r

include cover in
/-- If x lies in A and is not one of the exceptional centres, any
missing sign in A reaches points belonging only to B and only to C. -/
theorem exclusiveContacts {x : X} (nb : ¬ Confined M B x) (nc : ¬ Confined M C x)
    {d : ℕ} (rd : Red d) (miss : ∀ y, A y → M.L x y ≠ d) :
    (∃ y, B y ∧ ¬ A y ∧ ¬ C y ∧ M.L x y = d) ∧
    (∃ z, C z ∧ ¬ A z ∧ ¬ B z ∧ M.L x z = d) := by
  have h : ¬ ∀ y, M.L x y = d → C y := fun f ↦ nc ⟨d,rd,f⟩
  have g : ¬ ∀ y, M.L x y = d → B y := fun f ↦ nb ⟨d,rd,f⟩
  push Not at h g
  obtain ⟨y,xy,cy⟩ := h
  obtain ⟨z,xz,bz⟩ := g
  have ay : ¬ A y := fun e ↦ miss y e xy
  have az : ¬ A z := fun e ↦ miss z e xz
  exact ⟨⟨y,((cover y).resolve_left ay).resolve_right cy,ay,cy,xy⟩,
    ⟨z,((cover z).resolve_left az).resolve_left bz,az,bz,xz⟩⟩

include cover a b c in
theorem overlapAt {x : X} (na : ¬ Confined M A x) (nb : ¬ Confined M B x)
    (nc : ¬ Confined M C x) (ax : A x) (bx : B x) :
    ¬ C x ∧ ∀ d, Red d → ∃ y, C y ∧ ¬ A y ∧ ¬ B y ∧ M.L x y = d := by
  obtain ⟨r,rr,m⟩ := a x ax
  obtain ⟨s,rs,n⟩ := b x bx
  have diff : r ≠ s := by
    rintro rfl
    exact nc ⟨_,rr,fun y e ↦ ((cover y).resolve_left
      (fun t ↦ m y t e)).resolve_left (fun t ↦ n y t e)⟩
  have hit (d) (rd : Red d) : ∃ y, C y ∧ ¬ A y ∧ ¬ B y ∧ M.L x y = d := by
    have two : d = r ∨ d = s := by unfold Red at *; omega
    rcases two with rfl | rfl
    · exact (exclusiveContacts M cover (nb) (nc) rd m).2
    · have swap (y) : B y ∨ A y ∨ C y := by have := cover y; tauto
      obtain ⟨y,cy,by',ay,e⟩ :=
        (exclusiveContacts M swap (na) (nc) rd n).2
      exact ⟨y,cy,ay,by',e⟩
  refine ⟨fun cx ↦ ?_,hit⟩
  obtain ⟨d,rd,no⟩ := c x cx
  obtain ⟨y,cy,_,_,e⟩ := hit d rd
  exact no y cy e

include cover a b c in
/-- At most three exceptional vertices suffice for all three classes.
Every other point belongs to at most two blocks. If it lies in two,
it sees both red signs in the exclusive part of the remaining block. -/
theorem overlapContacts :
    ∃ E : Finset X, E.card ≤ 3 ∧ ∀ x ∉ E, A x → B x →
      ¬ C x ∧ ∀ d, Red d → ∃ y, C y ∧ ¬ A y ∧ ¬ B y ∧ M.L x y = d := by
  classical
  have pick {D : X → Prop} (p : Block M D) :
      ∃ F : Finset X, F.card ≤ 1 ∧ ∀ x ∉ F, ¬ Confined M D x := by
    by_cases h : ∃ x, Confined M D x
    · obtain ⟨x,hx⟩ := h
      exact ⟨{x},by simp,fun y hy e ↦ hy (Finset.mem_singleton.mpr (oneCentre M p e hx))⟩
    · exact ⟨∅,by simp,fun x _ e ↦ h ⟨x,e⟩⟩
  obtain ⟨F,f,u⟩ := pick a
  obtain ⟨G,g,v⟩ := pick b
  obtain ⟨H,h,w⟩ := pick c
  refine ⟨F ∪ G ∪ H,?_,fun x hx ax bx ↦ ?_⟩
  · have := Finset.card_union_le F G
    have := Finset.card_union_le (F ∪ G) H
    omega
  simp only [Finset.mem_union,not_or] at hx
  exact overlapAt M cover a b c (u x hx.1.1) (v x hx.1.2) (w x hx.2) ax bx

/-- No block contains the entire blue past or future of a point. -/
theorem blueOutside {d : ℕ} (blue : d = 3 ∨ d = 4) (p : Block M A) (x : X) :
    ∃ y, M.L x y = d ∧ ¬ A y := by
  have dl : d < code.k := by rcases blue with rfl | rfl <;> decide
  obtain ⟨u,xu,_⟩ := M.wit x x d (code.conv d) dl (sound.lawful.conv_lt dl)
    (by rw [M.L_self]; exact sound.lawful.cyc_conv_self dl)
  by_cases au : A u
  · obtain ⟨b,rb,miss⟩ := p u au
    obtain ⟨y,uy,yx⟩ := M.wit u x b (code.conv d)
      (by rcases rb with rfl | rfl <;> decide) (sound.lawful.conv_lt dl)
      (by rw [M.L_conv sound.lawful x u,xu]
          rcases blue with rfl | rfl <;> rcases rb with rfl | rfl <;> decide)
    exact ⟨y,by rw [M.L_conv sound.lawful y x,yx,sound.lawful.conv_conv dl],
      fun ay ↦ miss y ay uy⟩
  · exact ⟨u,xu,au⟩

/-- A cover by three blocks separated in the forward blue direction. -/
structure Partition where
  L : X → Prop
  H : X → Prop
  W : X → Prop
  cover : ∀ x, L x ∨ H x ∨ W x
  cut : ∀ x y, H x → L y → M.L x y ≠ 3
  low : Block M L
  high : Block M H
  wall : Block M W

namespace Partition

variable {M} (P : Partition M)

/-- Both sides of the blue cut have points other than any prescribed x. -/
private theorem another {D E : X → Prop} (cover : ∀ t, D t ∨ E t ∨ P.W t)
    (e : Block M E) (x : X) : ∃ y, D y ∧ x ≠ y := by
  classical
  by_contra! n
  have : Nonempty X := ⟨x⟩
  apply noCofiniteCover M {x} _ e P.wall
  intro y hy
  exact (cover y).resolve_left (fun d ↦ hy (Finset.mem_singleton.mpr (n y d).symm))

theorem noLow (x : X) : ¬ Confined M P.L x := by
  rintro ⟨d,rd,all⟩
  obtain ⟨y,hy,ne⟩ := P.another (D := P.H) (E := P.L)
    (fun t ↦ by have := P.cover t; tauto) P.low x
  obtain ⟨z,xz,yz⟩ := bracket M rd (.inl rfl) ne
  exact P.cut _ _ hy (all z xz) yz

theorem noHigh (x : X) : ¬ Confined M P.H x := by
  rintro ⟨d,rd,all⟩
  obtain ⟨y,ly,ne⟩ := P.another P.cover P.high x
  obtain ⟨z,xz,yz⟩ := bracket M rd (.inr rfl) ne
  exact P.cut _ _ (all z xz) ly (flip M (.inr rfl) yz)

/-- If W sees only red at x, x cannot lie on either side of the cut. -/
theorem centreInWall (x : X) (r : ∀ t, P.W t → x = t ∨ Red (M.L x t)) : P.W x := by
  have notWall {y} (h : M.L x y = 3 ∨ M.L x y = 4) : ¬ P.W y := by
    intro w
    rcases r _ w with e | e
    · rw [e,M.L_self] at h
      omega
    · unfold Red at e
      omega
  rcases P.cover x with l | h | w
  · obtain ⟨y,xy,n⟩ := blueOutside M (.inr rfl) P.low x
    have hy := ((P.cover y).resolve_left n).resolve_right (notWall (.inr xy))
    exact (P.cut _ _ hy l (flip M (.inr rfl) xy)).elim
  · obtain ⟨y,xy,n⟩ := blueOutside M (.inl rfl) P.high x
    have ly := (P.cover y).resolve_right (fun e ↦ notWall (.inl xy) (e.resolve_left n))
    exact (P.cut _ _ h ly xy).elim
  · exact w

/-- A whole signed neighbourhood in W would make W a star centred
at x, contradicting `separatorAway`. -/
theorem noWall (x : X) : ¬ Confined M P.W x := by
  rintro ⟨d,rd,all⟩
  have r (t) (wt : P.W t) := confinedSupport M P.wall rd all wt
  have wx := P.centreInWall x r
  obtain ⟨a,ra,miss⟩ := P.wall x wx
  have star {u v} (wu : P.W u) (wv : P.W v) (uv : Red (M.L u v)) :
      x = u ∨ x = v := by
    by_contra! n
    have ru := (r _ wu).resolve_left n.1
    have rv := (r _ wv).resolve_left n.2
    have nu := miss _ wu
    have nv := miss _ wv
    unfold Red at ra ru rv
    exact comparable M (a := M.L x u) (by unfold Red; omega) rfl (by omega) uv
  obtain ⟨u,v,wu,wv,nu,nv,r⟩ := separatorAway M P.cover P.low P.high P.cut x
  exact (star wu wv r).elim (Ne.symm nu) (Ne.symm nv)

/-- In a separated cover there are no exceptions in the overlap rule. -/
theorem exactContacts (x : X) :
    (P.L x → P.H x → ¬ P.W x ∧ ∀ d, Red d →
      ∃ y, P.W y ∧ ¬ P.L y ∧ ¬ P.H y ∧ M.L x y = d) ∧
    (P.H x → P.W x → ¬ P.L x ∧ ∀ d, Red d →
      ∃ y, P.L y ∧ ¬ P.H y ∧ ¬ P.W y ∧ M.L x y = d) ∧
    (P.W x → P.L x → ¬ P.H x ∧ ∀ d, Red d →
      ∃ y, P.H y ∧ ¬ P.W y ∧ ¬ P.L y ∧ M.L x y = d) := by
  have h (t) : P.H t ∨ P.W t ∨ P.L t := by have := P.cover t; tauto
  have w (t) : P.W t ∨ P.L t ∨ P.H t := by have := P.cover t; tauto
  exact ⟨overlapAt M P.cover P.low P.high P.wall (P.noLow x) (P.noHigh x) (P.noWall x),
    overlapAt M h P.high P.wall P.low (P.noHigh x) (P.noWall x) (P.noLow x),
    overlapAt M w P.wall P.low P.high (P.noWall x) (P.noLow x) (P.noHigh x)⟩

/-- The two blue sides may share at most one point. -/
theorem oneBoundary : Set.Subsingleton {x | P.L x ∧ P.H x} := by
  intro x hx y hy
  have nr := independentOverlap M P.cover P.low P.high P.wall x y hx hy
  have no := P.cut x y hx.2 hy.1
  have back : M.L x y ≠ 4 := fun e ↦ P.cut y x hy.2 hx.1 (flip M (.inr rfl) e)
  have lt : M.L x y < 5 := M.lt _ _
  apply (M.eq_zero_iff _ _).mp
  unfold Red at nr
  omega

/-- Two neighbours suffice to locate every sufficiently low or high
member of the specified signed neighbourhood. -/
theorem control {x : X} {d : ℕ} (rd : Red d) (miss : ∀ y, P.W y → M.L x y ≠ d) :
    ∃ F : Finset X, ∀ y, M.L x y = d →
      ((∀ t ∈ F, Red (M.L t y) ∨ M.L t y = 4) → P.L y ∧ ¬ P.H y ∧ ¬ P.W y) ∧
      ((∀ t ∈ F, Red (M.L t y) ∨ M.L t y = 3) → P.H y ∧ ¬ P.L y ∧ ¬ P.W y) := by
  classical
  have cov (t) : P.W t ∨ P.L t ∨ P.H t := by have := P.cover t; tauto
  obtain ⟨⟨u,lu,_,_,xu⟩,⟨v,hv,_,_,xv⟩⟩ :=
    exclusiveContacts M cov (P.noLow x) (P.noHigh x) rd miss
  refine ⟨{u,v},fun y xy ↦ ?_⟩
  have nw : ¬ P.W y := fun w ↦ miss y w xy
  constructor
  · intro low
    have uy := (low u (by simp)).resolve_left (comparable M rd xu xy)
    have nh : ¬ P.H y := fun h ↦ P.cut y u h lu (flip M (.inr rfl) uy)
    exact ⟨(P.cover y).resolve_right (fun t ↦ nw (t.resolve_left nh)),nh,nw⟩
  · intro high
    have vy := (high v (by simp)).resolve_left (comparable M rd xv xy)
    have nl : ¬ P.L y := fun l ↦ P.cut v y hv l vy
    exact ⟨((P.cover y).resolve_left nl).resolve_right nw,nl,nw⟩

/-- The same pair of extremes works across any finite family of cuts
whose walls all omit the chosen sign at x. The two extremes form a blue
edge, since both lie in the same signed neighbourhood. -/
theorem simultaneous {ι : Type*} [Finite ι] (Q : ι → Partition M) (F : Finset X)
    {x : X} {d : ℕ} (rd : Red d) (miss : ∀ i y, (Q i).W y → M.L x y ≠ d) :
    ∃ l h, M.L x l = d ∧ M.L x h = d ∧ M.L l h = 3 ∧
      (∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4) ∧
      (∀ t ∈ F, Red (M.L t h) ∨ M.L t h = 3) ∧
      ∀ i, (Q i).L l ∧ (Q i).H h := by
  classical
  let := Fintype.ofFinite ι
  choose test rule using fun i ↦ (Q i).control rd (miss i)
  let G := F ∪ Finset.univ.biUnion test
  have inc (i) {t} (e : t ∈ test i) : t ∈ G :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,e⟩)
  obtain ⟨l,xl,lo⟩ := extreme M rd (.inr rfl) x G
  obtain ⟨h,xh,hi⟩ := extreme M rd (.inl rfl) x (insert l G)
  have top (t) (e : t ∈ G) := hi t (Finset.mem_insert_of_mem e)
  refine ⟨l,h,xl,xh,(hi _ (by simp)).resolve_left (comparable M rd xl xh),
    fun t e ↦ lo t (Finset.mem_union_left _ e),fun t e ↦ top t (Finset.mem_union_left _ e),
    fun i ↦ ?_⟩
  exact ⟨((rule i l xl).1 (fun t e ↦ lo t (inc i e))).1,
    ((rule i h xh).2 (fun t e ↦ top t (inc i e))).1⟩

/-- At least one vertex supplies such a pair in every cut. -/
theorem extremes [Nonempty X] (F : Finset X) :
    ∃ l h, P.L l ∧ P.H h ∧ M.L l h = 3 ∧
      (∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4) ∧
      (∀ t ∈ F, Red (M.L t h) ∨ M.L t h = 3) := by
  obtain ⟨x,_,wx,_,_⟩ := separator M P.cover P.low P.high P.cut
  obtain ⟨d,rd,miss⟩ := P.wall x wx
  obtain ⟨l,h,_,_,lh,lo,hi,t⟩ := simultaneous (fun _ : Unit ↦ P) F rd (fun _ ↦ miss)
  exact ⟨l,h,(t ()).1,(t ()).2,lh,lo,hi⟩

end Partition

end RACatalog.S0N2.RA79
