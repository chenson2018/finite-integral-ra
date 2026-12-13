/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Exits

/-!
# The red graph of a representation of 79₈₃ needs at least four colours

The three cases of `Cut.classification` are all impossible on a cut
chosen by `Cut.stableExists`. Blue is oriented towards the opposite side.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} {M : code.Rep X} {k : X → Fin 3}

namespace Cut

variable (c : Cut M k) (proper : ProperThree M k) (s : c.Stable)
  {u : Bool} {i j r : Fin 3} {x y z : X}

private theorem mixedExit (p : c.profile u r j) (sx : c.Side u x)
    (mx : Mixed M k c.F x) (n : k x ≠ j) : Exits M k u j x := by
  obtain ⟨y,sy,hy,my⟩ := c.mixedPoint p
  refine ⟨n,y,hy,(c.orderSide sx sy).resolve_left fun e ↦ ?_⟩
  rcases (c.link sx sy).mp e with a | a
  · exact exclusive M a.2 mx
  · exact exclusive M a.2 my

private theorem kind (sx : c.Side u x) :
    (∃ i, c.profile u (k x) i ∧ Pure M k c.F x i) ∨
    (Mixed M k c.F x ∧ ∃ r, c.profile (!u) r (k x)) := by
  obtain ⟨y,sy,e⟩ := c.neighbour (!u) x (.inl rfl)
  rcases (c.link sx sy).mp (.inl e) with ⟨_,p⟩ | ⟨m,p⟩
  · exact .inl ⟨_,⟨_,sx,rfl,p⟩,p⟩
  · exact .inr ⟨m,_,_,sy,rfl,p⟩

include proper s in
-- A pure point of colour r targeting j sends blue into the remaining
-- colour i. With all targets present, every i must therefore exit to j.
private theorem notAll (u : Bool) (all : ∀ t, ∃ a, c.profile u a t) : False := by
  obtain ⟨r,p⟩ := all 0
  have rn : r ≠ 0 := by rintro rfl; exact c.irreflexive proper _ _ p
  obtain ⟨i,ir,iz⟩ : ∃ i : Fin 3, i ≠ r ∧ i ≠ 0 :=
    (show ∀ a : Fin 3, ∃ i, i ≠ a ∧ i ≠ 0 by decide) _
  obtain ⟨_,pr⟩ := all r
  obtain ⟨_,pi⟩ := all i
  obtain ⟨y,hy,b⟩ := c.barrierExists proper s p iz
  have ey := (eitherExit proper y (show k y ≠ r by omega) (by omega) rn u).resolve_right
    fun ⟨_,t,ht,e⟩ ↦ b.2 t ht e
  obtain ⟨d,sub,f⟩ := s _ _ _ p {y}
  obtain ⟨x,_,hx,_,out⟩ := d.pureExit f iz.symm
  exact noAlternation proper (c.exitBlock proper s pr) (c.exitBlock proper s pi) hx hy
    (out y (sub (Finset.mem_singleton_self _)) hy) ey

include proper s in
-- A point of colour r without an exit to i cannot have a red contact
-- with a pure point targeting i. Its two signed contacts on this side
-- must both be mixed points of colour i, hence both exit to j.
private theorem notThree (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (low : ∀ x y, c.profile u x y ↔ (x = j ∧ y = i) ∨ (x = r ∧ y = j))
    (high : ∀ x y, c.profile (!u) x y ↔ x = r ∧ y = i) : False := by
  have pi := (low j i).mpr (.inl ⟨rfl,rfl⟩)
  have pj := (low r j).mpr (.inr ⟨rfl,rfl⟩)
  obtain ⟨z,hz,b⟩ := c.barrierExists proper s pi ir.symm
  have ez := (eitherExit proper z b.1 (by omega) ij u).resolve_left
    fun ⟨_,t,ht,e⟩ ↦ b.2 t ht e
  obtain ⟨a,ra,miss⟩ := c.exitBlock proper s pj z ez
  obtain ⟨x,sx,zx⟩ := c.neighbour u z ra
  have red : Red (M.L z x) := zx.symm ▸ ra
  have n := proper z x red
  rcases c.kind sx with ⟨t,p,q⟩ | ⟨mx,t,p⟩
  · rcases (low _ _).mp p with ⟨_,rfl⟩ | ⟨e,_⟩
    · exact (c.isolated sx q).2 z b (reverseRed M red)
    · exact n (hz.trans e.symm)
  · have eq := ((high _ _).mp p).2
    exact miss x (c.mixedExit pj sx mx (by omega)) zx

private theorem opposite {a b : X} (e : M.L a b = 1) : M.L b a = 2 := by
  rw [M.L_conv sound.lawful a b,e]; rfl

private theorem uniform {A : X → Prop} (b : Block M A) (hx : A x) (hy : A y)
    (hz : A z) (xy : Red (M.L x y)) (xz : Red (M.L x z)) : M.L x y = M.L x z := by
  obtain ⟨d,rd,miss⟩ := b x hx
  have := miss y hy
  have := miss z hz
  unfold Red at *
  omega

include proper in
-- Both mixed colours occur on this side. A common blue predecessor
-- of two such points has the third colour and exits to both.
private theorem doubleExit (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (bi : Block M (Exits M k u i)) (bj : Block M (Exits M k u j))
    (hx : k x = i) (hy : k y = j) (ex : Exits M k u j x) (ey : Exits M k u i y) :
    ∃ w, k w = r ∧ Exits M k u i w ∧ Exits M k u j w := by
  have val : ∀ a : Fin 5, code.cyc (flow (!u)) (flow u) a = true := by
    cases u <;> decide +kernel
  obtain ⟨w,xw,wy⟩ := M.wit x y (flow (!u)) (flow u)
    (by cases u <;> decide) (by cases u <;> decide) (val ⟨_,M.lt _ _⟩)
  have wx : M.L w x = flow u := by simpa using (back (u := !u) xw)
  have ni : k w ≠ i := fun e ↦ noAlternation proper bi bj e hy wy ey
  have nj : k w ≠ j := fun e ↦ noAlternation proper bj bi e hx wx ex
  exact ⟨w,by omega,⟨ni,x,hx,wx⟩,⟨nj,y,hy,wy⟩⟩

include proper s in
-- Given w → x and y → w, the block for j forbids x → t for any t
-- exiting to j. Propagate the sign at y to a second point y' using
-- one pure point red to both. This rules out the other exit for t.
private theorem conflict (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (pi : c.profile u r i) (pj : c.profile u r j)
    (hi : c.profile (!u) r i) (hj : c.profile (!u) r j)
    {w : X} (wi : Exits M k u i w) (wj : Exits M k u j w)
    (hx : k x = i) (hy : k y = j) (ex : Exits M k u j x) (ey : Exits M k u i y)
    (sx : c.Side u x) (wx : M.L w x = 1) (wy : M.L w y = 2) : False := by
  classical
  have bi := c.exitBlock proper s pi
  have bj := c.exitBlock proper s pj
  -- A high pure point h of colour r targeting j receives blue from x.
  obtain ⟨h,sh,kh,q⟩ := hj
  have xh := (c.orderSide sx sh).resolve_left fun a ↦ ij (hx.symm.trans
    ((c.pureLink sh (by simpa using sx) q).mp (reverseRed M a)))
  have eh : Exits M k (!u) i h := ⟨by omega,x,hx,back xh⟩
  obtain ⟨v,xv,nv,hv⟩ := outsideBlock M (c.exitBlock proper s hi) eh
    (xh.symm ▸ blue u) (.inr rfl)
  have n₁ := proper x v (.inr xv)
  have n₂ := proper h v hv
  have kv : k v = j := by omega
  have ev := (eitherWay proper u (show k v ≠ i by omega)).resolve_right nv
  -- The cyclic completion of v → x has colour r.
  obtain ⟨t,xt,tv⟩ := M.wit x v 1 1 (by decide) (by decide) (by rw [xv]; decide)
  have nt := proper x t (.inl xt)
  have mt := proper t v (.inl tv)
  have et := (eitherExit proper t (by omega) (by omega) ij u).resolve_right (by
    intro e
    have eq := uniform bj ex wj e (.inr (opposite wx)) (.inl xt)
    rw [opposite wx,xt] at eq
    contradiction)
  -- A single point p in the i-block links y to v in red.
  obtain ⟨d,sub,f⟩ := s _ _ _ pj {y,v}
  obtain ⟨p,_,hp,qp,out⟩ := d.pureExit f ij.symm
  obtain ⟨a,fa,ha⟩ := d.full i
  have ep : Exits M k u i p := ⟨by omega,a,ha,out _ fa ha⟩
  have yp := (qp y (sub (by simp))).mpr hy
  have vp := (qp v (sub (by simp))).mpr kv
  have eq := uniform bi ep ey ev (reverseRed M yp) (reverseRed M vp)
  have eq' : M.L y p = M.L v p := by rw [M.L_conv sound.lawful p y,
    M.L_conv sound.lawful p v,eq]
  have yw : M.L y w = 1 := by rw [M.L_conv sound.lawful w y,wy]; rfl
  have bad := (uniform bi ey wi ep (.inl yw) yp).trans
    (eq'.trans (uniform bi ev ep et vp (.inr (opposite tv))))
  rw [yw,opposite tv] at bad
  contradiction

include proper s in
private theorem notFour (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (low : ∀ x y, c.profile u x y ↔ x = r ∧ (y = i ∨ y = j))
    (high : ∀ x y, c.profile (!u) x y ↔ x = r ∧ (y = i ∨ y = j)) : False := by
  have pi := (low r i).mpr ⟨rfl,.inl rfl⟩
  have pj := (low r j).mpr ⟨rfl,.inr rfl⟩
  have hi := (high r i).mpr ⟨rfl,.inl rfl⟩
  have hj := (high r j).mpr ⟨rfl,.inr rfl⟩
  have bi := c.exitBlock proper s pi
  have bj := c.exitBlock proper s pj
  obtain ⟨a,sa,ha,ma⟩ := c.mixedPoint hi
  obtain ⟨b,sb,hb,mb⟩ := c.mixedPoint hj
  rw [Bool.not_not] at sa sb
  obtain ⟨w,hw,wi,wj⟩ := doubleExit proper ij ir jr bi bj ha hb
    (c.mixedExit pj sa ma (by omega)) (c.mixedExit pi sb mb (by omega))
  have hit {t : X} (st : c.Side u t) (wt : Red (M.L w t)) :
      (k t = i ∧ Exits M k u j t) ∨ (k t = j ∧ Exits M k u i t) := by
    have n := proper w t wt
    rcases c.kind st with ⟨d,p,_⟩ | ⟨m,d,p⟩
    · exact (n (hw.trans ((low _ _).mp p).1.symm)).elim
    rcases ((high _ _).mp p).2 with e | e
    · exact .inl ⟨e,c.mixedExit pj st m (by omega)⟩
    · exact .inr ⟨e,c.mixedExit pi st m (by omega)⟩
  obtain ⟨x,sx,wx⟩ := c.neighbour u w (.inl rfl)
  obtain ⟨y,sy,wy⟩ := c.neighbour u w (.inr rfl)
  rcases hit sx (.inl wx) with ⟨hx,ex⟩ | ⟨hx,ex⟩ <;>
    rcases hit sy (.inr wy) with ⟨hy,ey⟩ | ⟨hy,ey⟩
  · have := uniform bj wj ex ey (.inl wx) (.inr wy)
    omega
  · exact c.conflict proper s ij ir jr pi pj hi hj wi wj hx hy ex ey sx wx wy
  · exact c.conflict proper s ij.symm jr ir pj pi hj hi wj wi hx hy ex ey sx wx wy
  · have := uniform bi wi ex ey (.inl wx) (.inr wy)
    omega

include proper s in
theorem unstable : False := by
  have bad (u) (h : shapes (c.profile u) (c.profile (!u))) : False := by
    obtain ⟨i,r,j,ir,ij,rj,d⟩ := h
    rcases d with ⟨a,_⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · exact c.notAll proper s u a
    · exact c.notThree proper s ij ir rj.symm b (by simpa using a)
    · exact c.notFour proper s ij ir rj.symm a b
  exact (c.classification proper).elim (bad false) (bad true)

end Cut

/-- No proper three-colouring of the red graph exists, even on an infinite base. -/
theorem noProperThree [Nonempty X] (M : code.Rep X) (k : X → Fin 3) :
    ¬ ProperThree M k := by
  intro proper
  obtain ⟨c,s⟩ := Cut.stableExists proper
  exact c.unstable proper s

/-- Every nonempty saturated network for the catalog algebra has a finite
red subgraph of chromatic number at least four. -/
theorem catalogFour {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    ∃ F : Finset X, ∀ k : X → Fin 3, ∃ x ∈ F, ∃ y ∈ F, Red (R.L x y) ∧ k x = k y := by
  have : Nonempty X := ⟨root⟩
  exact finiteObstruction _ (noProperThree _)

end RACatalog.S0N2.RA79
