/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Init

/-!
# Pentagons in algebra 1300

Assume that two points joined by an arrow have just one common A-neighbour.
We study the lines through a point x, i.e. the maximal cliques of A containing
x. Three such lines force a cyclic orientation across them. A pentagon forces
three lines through each of its points, and every such branching point in turn
forces incompatible pentagons.
-/

@[expose] public section

namespace RACatalog.S2N1.RA1300

structure Geometry (X : Type) where
  A : X → X → Prop
  R : X → X → Prop
  aSym {x y} : A x y → A y x
  aNe {x y} : A x y → x ≠ y
  rNe {x y} : R x y → x ≠ y
  rNotA {x y} : R x y → ¬ A x y
  rAsym {x y} : R x y → ¬ R y x
  noTrans {x y z} : R x y → R y z → ¬ R x z
  common {x y z} : x ≠ y → ¬ A x y → A x z → A y z → R x y ∨ R y x
  mid {x y} : R x y → ∃ z, A x z ∧ A y z
  unique {x y z w} : x ≠ y → ¬ A x y → A x z → A y z → A x w → A y w → z = w
  third {x y} : A x y → ∃ z, A x z ∧ A y z
  signs {x y} : x ≠ y → (∃ z, A x z ∧ R z y) ∧ (∃ z, A x z ∧ R y z)
  aPath {x y} : A x y → ∃ z, R x z ∧ R z y

namespace Geometry

variable {X : Type} (G : Geometry X) {x y z w t u v : X}

def N (x y : X) := G.R x y ∨ G.R y x

def Branch (x : X) := ∃ u v w, G.A x u ∧ G.A x v ∧ G.A x w ∧ G.N u v ∧ G.N v w ∧ G.N w u

theorem ne (h : G.N x y) : x ≠ y := h.elim G.rNe (fun k => (G.rNe k).symm)
theorem na (h : G.N x y) : ¬G.A x y := h.elim G.rNotA (fun k e => G.rNotA k (G.aSym e))
theorem nn (h : G.A x y) : ¬G.N x y := fun e => G.na e h

theorem same (p : G.A x y) (q : G.A x z) (h : ¬G.N y z) (e : y ≠ z) : G.A y z := by
  exact Classical.byContradiction fun k => h (G.common e k (G.aSym p) (G.aSym q))

theorem across (p : G.A x y) (q : G.A x z) (r : G.A x w)
    (h : G.N y z) (k : ¬G.N z w) : G.N y w := by
  by_cases e : z = w
  · exact e ▸ h
  by_cases f : y = w
  · exact False.elim (k (f ▸ Or.symm h))
  apply Classical.byContradiction
  intro g
  exact G.aNe r (G.unique (G.ne h) (G.na h) (G.aSym p) (G.aSym q)
    (G.same p r g f) (G.same q r k e))

theorem cycle (p : G.N x y) (q : G.N y z) (r : G.N z x) :
    G.R x y ↔ G.R y z := by
  unfold N at *
  have := @G.noTrans
  grind

theorem other (b : G.Branch x) (p : G.A x y) (q : G.A x z) :
    ∃ t, G.A x t ∧ G.N t y ∧ G.N t z := by
  obtain ⟨u,v,w,i,j,k,uv,vw,wu⟩ := b
  have cover {a b} (ha : G.A x a) (hb : G.A x b) (ab : G.N a b) {c} (hc : G.A x c) :
      G.N a c ∨ G.N b c := Classical.or_iff_not_imp_right.mpr (G.across ha hb hc ab)
  have uy := cover i j uv p
  have vy := cover j k vw p
  have wy := cover k i wu p
  have uz := cover i j uv q
  have vz := cover j k vw q
  have wz := cover k i wu q
  by_cases e : G.N u y ∧ G.N u z
  · exact ⟨u,i,e⟩
  by_cases f : G.N v y ∧ G.N v z
  · exact ⟨v,j,f⟩
  exact ⟨w,k,by grind⟩

theorem uniform (b : G.Branch x) (p : G.A x t) (q : G.A x y) (r : G.A x w)
    (h : G.N t y) (a : G.A y w) : G.R t y ↔ G.R t w := by
  obtain ⟨u,i,j,k⟩ := G.other b p q
  have l := G.across i q r k (G.nn a)
  have n := G.across p q r h (G.nn a)
  exact (G.cycle j h (Or.symm k)).symm.trans (G.cycle j n (Or.symm l))

structure Pent (t x y z w : X) : Prop where
  tx : G.A t x
  xy : G.A x y
  yz : G.A y z
  zw : G.A z w
  wt : G.A w t
  ty : G.N t y
  xz : G.N x z
  yw : G.N y w
  zt : G.N z t
  wx : G.N w x

theorem rot (P : G.Pent t x y z w) : G.Pent x y z w t :=
  ⟨P.xy,P.yz,P.zw,P.wt,P.tx,P.xz,P.yw,P.zt,P.wx,P.ty⟩

theorem refl (P : G.Pent t x y z w) : G.Pent y x t w z :=
  ⟨G.aSym P.xy,G.aSym P.tx,G.aSym P.wt,G.aSym P.zw,G.aSym P.yz,
    Or.symm P.ty,Or.symm P.wx,Or.symm P.zt,Or.symm P.yw,Or.symm P.xz⟩

/-- All points on xy other than x and y see t in a direction determined by zt. -/
theorem side (P : G.Pent t x y z w) (p : G.A x v) (q : G.A y v) :
    G.R t v ↔ G.R z t := by
  have tv := G.across (G.aSym P.tx) P.xy p P.ty (G.nn q)
  have zv := G.across P.yz (G.aSym P.xy) q (Or.symm P.xz) (G.nn p)
  exact (G.cycle P.zt tv (Or.symm zv)).symm

theorem turn (P : G.Pent t x y z w) : (G.R t y ↔ G.R z t) ↔ G.Branch x := by
  have i := G.aSym P.tx
  constructor
  · intro e
    obtain ⟨⟨v,p,q⟩,⟨u,r,s⟩⟩ := G.signs (G.aNe i)
    have aux {k} (a : G.A x k) (b : G.N t k) (d : ¬(G.R t k ↔ G.R t y)) : G.Branch x := by
      have c : k ≠ y := by intro e; subst k; exact d Iff.rfl
      by_cases h : G.N y k
      · exact ⟨t,y,k,i,P.xy,a,P.ty,h,Or.symm b⟩
      exact False.elim (d ((G.side P a (G.same P.xy a h c.symm)).trans e.symm))
    by_cases f : G.R t y
    · exact aux p (Or.inr q) (fun h => G.rAsym q (h.mpr f))
    · exact aux r (Or.inl s) (fun h => f (h.mp s))
  · intro b
    obtain ⟨v,p,q⟩ := G.third P.xy
    exact (G.uniform b i P.xy p P.ty q).trans (G.side P p q)

theorem adjacent (P : G.Pent t x y z w) : G.R z t ↔ G.R y w := by
  have i := G.turn P
  have j := G.turn (G.refl P)
  have k : G.R t y ∨ G.R y t := P.ty
  have l : G.R y w ∨ G.R w y := P.yw
  have := @G.rAsym
  grind

theorem orient (P : G.Pent t x y z w) : G.R t y ↔ G.R x z :=
  (G.adjacent (G.rot (G.rot (G.rot P)))).symm

theorem branch (P : G.Pent t x y z w) : G.Branch x :=
  (G.turn P).mp ((G.orient P).trans ((G.orient (G.rot P)).trans (G.adjacent P).symm))

theorem close (tx : G.A t x) (xy : G.A x y) (yz : G.A y z)
    (ty : G.N t y) (xz : G.N x z) (zt : G.N z t) : ∃ w, G.Pent t x y z w := by
  have h : ∃ w, G.A z w ∧ G.A w t := by
    rcases zt with h|h
    · obtain ⟨w,p,q⟩ := G.mid h
      exact ⟨w,p,G.aSym q⟩
    · obtain ⟨w,p,q⟩ := G.mid h
      exact ⟨w,q,G.aSym p⟩
  obtain ⟨w,zw,wt⟩ := h
  have yw : G.N y w := by
    apply G.common _ _ yz (G.aSym zw)
    · rintro rfl
      exact G.na ty (G.aSym wt)
    · intro yw
      have e := G.unique (G.ne ty) (G.na ty) tx (G.aSym xy) (G.aSym wt) yw
      exact G.na xz (e.symm ▸ G.aSym zw)
  have wx : G.N w x := by
    apply G.common _ _ wt (G.aSym tx)
    · rintro rfl
      exact G.na xz (G.aSym zw)
    · intro wx
      have e := G.unique (G.ne xz) (G.na xz) xy (G.aSym yz) (G.aSym wx) zw
      exact G.na ty (e.symm ▸ G.aSym wt)
  exact ⟨w,tx,xy,yz,zw,wt,ty,xz,yw,zt,wx⟩

/-- If t and y are on different lines at x, a change of direction forces
the next edge to leave the line xy. -/
theorem extend (b : G.Branch x) (tx : G.A t x) (xy : G.A x y) (yz : G.A y z)
    (ty : G.N t y) (zt : G.N z t) (flip : ¬(G.R t y ↔ G.R t z)) :
    ∃ w, G.Pent t x y z w := by
  have xz : G.N x z := by
    apply G.common _ _ xy (G.aSym yz)
    · rintro rfl
      exact G.na zt (G.aSym tx)
    · intro xz
      exact flip (G.uniform b (G.aSym tx) xy xz ty yz)
  exact G.close tx xy yz ty xz zt

theorem straight (P : G.Pent t x y z w) : G.R t y ↔ G.R z t :=
  (G.turn P).mpr (G.branch P)

theorem noBranch (b : G.Branch x) (xy : G.A x y) : False := by
  obtain ⟨u,xu,uy⟩ := (G.signs (G.aNe xy)).1
  obtain ⟨v,yv,vu⟩ := (G.signs (G.rNe uy).symm).1
  obtain ⟨z,P⟩ := G.extend b (G.aSym xu) xy yv (.inl uy) (.inl vu)
    (fun e => G.rAsym vu (e.mp uy))
  have xv := (G.orient P).mp uy
  have zx := (G.straight (G.rot P)).mp xv
  obtain ⟨w,yw,vw⟩ := G.third yv
  have by' := G.branch (G.rot P)
  have xw := (G.uniform by' (G.aSym xy) yv yw P.xz vw).mp xv
  have zw := G.across P.zw (G.aSym yv) vw (Or.symm P.yw) (G.nn yw)
  have wz := Or.resolve_left zw (G.noTrans zx xw)
  have nwu : ¬G.R w u := by
    intro wu
    obtain ⟨q,Q⟩ := G.close (G.aSym P.wt) (G.aSym P.zw) vw (.inr vu) zw (.inl wu)
    exact G.rAsym vu ((G.straight Q).mpr wu)
  obtain ⟨n,xn,wn⟩ := (G.signs (G.rNe xw)).2
  obtain ⟨q,Q⟩ := G.extend by' (G.aSym yw) (G.aSym xy) xn (.inr xw) (.inr wn)
    (fun e => G.rAsym xw (e.mpr wn))
  have ny := Or.resolve_left Q.xz (fun yn => G.rAsym xw ((G.orient Q).mpr yn))
  have un : G.A u n := by
    apply G.same xu xn
    · rintro (h|h)
      · exact G.noTrans h ny uy
      · exact G.noTrans h uy ny
    · rintro rfl
      exact nwu wn
  have zn : G.A z n := by
    apply G.same (G.aSym P.wt) un
    · rintro (h|h)
      · exact G.noTrans wz h wn
      · exact G.noTrans wn h wz
    · rintro rfl
      exact G.rNotA zx (G.aSym xn)
  exact G.aNe un (G.unique (G.rNe zx) (G.rNotA zx) P.wt xu zn xn)


/-! ## The case of two lines at every point -/

def Far (x y : X) : Prop := x ≠ y ∧ ¬ G.A x y ∧ ¬ G.R x y ∧ ¬ G.R y x

private theorem symmN {x y} (h : G.N x y) : G.N y x := Or.symm h

private theorem middle {x y} (h : G.N x y) : ∃ z, G.A x z ∧ G.A y z := by
  rcases h with h|h
  · exact G.mid h
  · obtain ⟨z, yz, xz⟩ := G.mid h
    exact ⟨z, xz, yz⟩

private theorem symmFar {x y} (h : G.Far x y) : G.Far y x :=
  ⟨Ne.symm h.1, fun a => h.2.1 (G.aSym a), h.2.2.2, h.2.2.1⟩

private theorem noMiddle {x y z} (h : G.Far x y) (xz : G.A x z) (yz : G.A y z) : False :=
  (G.common h.1 h.2.1 xz yz).elim h.2.2.1 h.2.2.2

private theorem uniqueN {x y z w} (h : G.N x y) (xz : G.A x z) (yz : G.A y z)
    (xw : G.A x w) (yw : G.A y w) : z = w :=
  G.unique (G.ne h) (G.na h) xz yz xw yw

/-- A path of three A-edges with neither turn collinear has far endpoints.
An arrow between them would close an induced pentagon. -/
private theorem farPath {a b c d} (ab : G.A a b) (bc : G.A b c)
    (cd : G.A c d) (ac : G.N a c) (bd : G.N b d) : G.Far a d := by
  have ne : a ≠ d := by
    rintro rfl
    exact G.na ac (G.aSym cd)
  have na : ¬ G.A a d := fun ad => G.ne bd (G.uniqueN ac ab (G.aSym bc) ad cd)
  have no : ¬ G.N a d := by
    intro ad
    obtain ⟨e,P⟩ := G.close ab bc cd ac bd (Or.symm ad)
    exact G.noBranch (G.branch P) bc
  exact ⟨ne, na, fun r => no (.inl r), fun r => no (.inr r)⟩

private theorem crossFar {x y b c z} (far : G.Far x y) (xb : G.A x b)
    (xc : G.A x c) (bc : G.A b c) (cy : G.N c y) (bz : G.A b z)
    (yz : G.A y z) : G.N z c := by
  have ne : z ≠ c := by
    rintro rfl
    exact G.na cy (G.aSym yz)
  have xz : x ≠ z := by
    rintro rfl
    exact far.2.1 (G.aSym yz)
  refine G.common ne (fun zc => ?_) (G.aSym bz) (G.aSym bc)
  exact G.aNe bc (G.unique xz (fun h => G.noMiddle far h yz)
    xb (G.aSym bz) xc zc)

/-- Two neighbours of x joined by arrows to a far point y lie on distinct
lines through x. -/
private theorem separate {x y b c} (far : G.Far x y) (xb : G.A x b)
    (xc : G.A x c) (by' : G.N b y) (cy : G.N c y) (ne : b ≠ c) : G.N b c := by
  refine G.common ne (fun bc => ?_) (G.aSym xb) (G.aSym xc)
  obtain ⟨z, bz, yz⟩ := G.middle by'
  obtain ⟨w, cw, yw⟩ := G.middle cy
  have zc := G.crossFar far xb xc bc cy bz yz
  have wb := G.crossFar far xc xb (G.aSym bc) by' cw yw
  exact G.noMiddle (G.farPath (G.aSym bz) bc cw zc (G.symmN wb))
    (G.aSym yz) (G.aSym yw)

private theorem another {x y b} (far : G.Far x y) (xb : G.A x b)
    (by' : G.N b y) : ∃ u, G.A x u ∧ G.N u y ∧ G.N b u := by
  obtain ⟨⟨v, xv, vy⟩, w, xw, yw⟩ := G.signs far.1
  rcases by' with h|h
  · have ne : b ≠ w := by
      rintro rfl
      exact G.rAsym h yw
    exact ⟨w, xw, .inr yw, G.separate far xb xw (.inl h) (.inr yw) ne⟩
  · have ne : b ≠ v := by
      rintro rfl
      exact G.rAsym h vy
    exact ⟨v, xv, .inl vy, G.separate far xb xv (.inr h) (.inl vy) ne⟩

/-- Complete the three-edge path to a hexagon by taking the other line at
both ends. -/
private theorem hexagon {a b c d} (ab : G.A a b) (bc : G.A b c)
    (cd : G.A c d) (ac : G.N a c) (bd : G.N b d) :
    ∃ u v, G.A a u ∧ G.A u v ∧ G.A v d ∧ G.N b u ∧ G.N c v ∧ G.N a v ∧ G.N u d := by
  have far := G.farPath ab bc cd ac bd
  obtain ⟨u, au, ud, bu⟩ := G.another far ab bd
  obtain ⟨v, uv, dv⟩ := G.middle ud
  have ne : a ≠ v := by
    rintro rfl
    exact far.2.1 (G.aSym dv)
  have av := G.common ne (fun h => G.noMiddle far h dv) au (G.aSym uv)
  have cv : c ≠ v := by
    rintro rfl
    exact G.ne bu (G.uniqueN ac ab (G.aSym bc) au (G.aSym uv))
  exact ⟨u, v, au, uv, G.aSym dv, bu,
    G.separate (G.symmFar far) (G.aSym cd) dv (G.symmN ac) (G.symmN av) cv,
    av, ud⟩

/-- The paths x-n-m and p-k-m meet m on a common line. The path x-u-v-p
connects the two other ends. An extra neighbour of u gives two cyclic
arrow triangles with a shared arrow at m. -/
private theorem transfer {x n m p k u v}
    (xn : G.A x n) (nm : G.A n m) (pk : G.A p k) (km : G.A k m)
    (xm : G.N x m) (pm : G.N p m)
    (xu : G.A x u) (uv : G.A u v) (vp : G.A v p)
    (un : G.N u n) (vk : G.N v k) (xv : G.N x v) (up : G.N u p) :
    G.R x m ↔ G.R p m := by
  have um := G.farPath (G.aSym xu) xn nm un xm
  have vm := G.farPath vp pk km vk pm
  obtain ⟨z, uz, zm, xz⟩ := G.another um (G.aSym xu) xm
  have vz : v ≠ z := by
    rintro rfl
    exact zm.elim vm.2.2.1 vm.2.2.2
  have a : G.A v z := by
    apply G.same uv uz _ vz
    exact fun h => G.noBranch ⟨x,v,z,G.aSym xu,uv,uz,xv,h,Or.symm xz⟩ uv
  have pz := G.across vp (G.aSym uv) a (Or.symm up) (G.nn uz)
  exact (G.cycle xm (Or.symm zm) (Or.symm xz)).trans
    (G.cycle pm (Or.symm zm) (Or.symm pz)).symm

/-- For a fixed middle point n, the arrow direction to m is constant on
the other line through n. The proof uses a third point k on the line n-m
and transfers each orientation through a common auxiliary point p. -/
private theorem uniformTwo {x y n m} (xn : G.A x n) (yn : G.A y n)
    (nm : G.A n m) (xm : G.N x m) (ym : G.N y m) : G.R x m ↔ G.R y m := by
  obtain ⟨k, nk, mk⟩ := G.third nm
  have xk := G.across (G.aSym xn) nm nk xm (G.nn mk)
  have yk := G.across (G.aSym yn) nm nk ym (G.nn mk)
  obtain ⟨u, xu, un⟩ := (G.signs (G.aNe xn)).1
  obtain ⟨v, p, uv, vp, pk, xv, np, up, vk⟩ :=
    G.hexagon (G.aSym xu) xn nk (.inl un) xk
  have pm := G.across (G.aSym pk) (G.aSym nk) (G.aSym mk) (Or.symm np) (G.nn nm)
  have left := G.transfer xn nm pk (G.aSym mk) xm pm xu uv vp (.inl un) vk xv up
  obtain ⟨s, t, ys, st, tp, ns, kt, yt, sp⟩ :=
    G.hexagon yn nk (G.aSym pk) yk np
  have right := G.transfer yn nm pk (G.aSym mk) ym pm ys st tp (G.symmN ns)
    (G.symmN kt) yt sp
  exact left.trans right.symm

/-- There is no two-line geometry for algebra 1300 containing even one A-edge. -/
theorem impossible {x y : X} (h : G.A x y) : False := by
  obtain ⟨m, xm, my⟩ := G.aPath h
  obtain ⟨n, xn, mn⟩ := G.mid xm
  have yn : G.A y n := by
    by_cases a : G.A y n
    · exact a
    have ne : y ≠ n := by
      rintro rfl
      exact G.rNotA my mn
    have yn' := G.common ne a (G.aSym h) (G.aSym xn)
    have far := G.farPath mn (G.aSym xn) h (.inr xm) (G.symmN yn')
    exact (far.2.2.1 my).elim
  exact G.rAsym my ((G.uniformTwo xn yn (G.aSym mn) (.inl xm) (.inr my)).mp xm)

end Geometry
end RACatalog.S2N1.RA1300
