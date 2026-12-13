/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OffSigns

/-! # The two remaining blue exits in a colouring off one point -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OffPoint
open Deletion
variable {X : Type*} {M : code.Rep X} {e : X} {k : X → Fin 3}
  {u : Bool} {i j r : Fin 3} {d a : ℕ} {b : X}

/-- Every member of the indicated exit class needs the exceptional vertex
to realize the opposite of its sign in the block. -/
def Bad (M : code.Rep X) (e : X) (k : X → Fin 3) (u : Bool) (i j : Fin 3) (d : ℕ) :=
  ∀ ⦃x⦄, k x = i → Exits M e k u j x → M.L x e = 3-d

namespace Cut
variable (c : Cut M e k) (proper : OffPoint M e k) (s : c.Stable)

include proper in
private theorem pureWays (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (sb : c.Side u b) (hb : k b = r) (q : Pure M k c.F b j) :
    Exits M e k u i b ∧ Exits M e k (!u) j b := by
  have m : ¬ Exits M e k u j b := by
    rintro ⟨_,_,t,ot,ht,bt⟩
    exact (c.isolated sb q).1.2.2 t ot ht bt
  have ob := c.side_ne sb
  exact ⟨(eitherExit proper ob (by omega) (by omega) ij u).resolve_right m,
    (eitherWay proper u ob (by omega)).resolve_left m⟩

include proper in
private theorem exception (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (sj : Sign M e k u j i d) (ti : Sign M e k (!u) i j a)
    (bi : Bad M e k u i j d) (bj : Bad M e k (!u) j i a)
    (sb : c.Side u b) (hb : k b = r) (q : Pure M k c.F b j) :
    M.L b e = flow u := by
  obtain ⟨ei,ej⟩ := c.pureWays proper ij ir jr sb hb q
  have ob := c.side_ne sb
  have red : Red (M.L b e) ∨ M.L b e = flow u := by
    rcases sb e c.mem with h | h
    · exact .inl (reverseRed M h)
    · right
      cases u
      · exact back (M := M) (u := true) h
      · exact back (M := M) (u := false) h
  apply red.resolve_left
  intro be
  obtain ⟨x,ox,hx,bx⟩ := proper.signed ob (show k b ≠ i by omega) ti.1
  obtain ⟨y,oy,hy,by'⟩ := proper.signed ob (show k b ≠ j by omega) sj.1
  have ex := (eitherWay proper u ox (show k x ≠ j by omega)).resolve_right fun f ↦ by
    have rx := rev ti.1 bx
    have := ti.2 hx f ej (rx.symm ▸ rr ti.1)
    have := ti.1
    unfold Red at *
    omega
  have ey := (eitherWay proper u oy (show k y ≠ i by omega)).resolve_left fun f ↦ by
    have ry := rev sj.1 by'
    have := sj.2 hy f ei (ry.symm ▸ rr sj.1)
    have := sj.1
    unfold Red at *
    omega
  have xe := bi hx ex
  have ye := bj hy ey
  have ⟨l,m⟩ := cyc ti.1 bx be (xe.symm ▸ rr sj.1)
  have ⟨n,_⟩ := cyc sj.1 by' be (ye.symm ▸ rr ti.1)
  have := sj.1
  unfold Red at *
  omega

include proper s in
/-- A successor of e in j would put e into the block of exits to j,
contradicting the opposite sign at a mixed i point. -/
private theorem noExit (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (pi : c.profile u r i) (pj : c.profile u r j) (hi : c.profile (!u) r i)
    (si : Sign M e k u i j d) (sj : Sign M e k u j i d) (ti : Sign M e k (!u) i j a)
    (bi : Bad M e k u i j d) (bj : Bad M e k (!u) j i a)
    {z : X} (oz : z ≠ e) (hz : k z = j) (ez : M.L e z = flow u) : False := by
  have block := c.exitBlockWith proper s pj
    (fun f _ ↦ f.exception proper ij ir jr sj ti bi bj) oz hz ez
  obtain ⟨x,sx,hx,mx⟩ := c.mixedPoint hi
  rw [Bool.not_not] at sx
  have ex := c.mixedExit pj sx mx (by omega)
  obtain ⟨f,sub,p⟩ := s _ _ _ pi {x}
  obtain ⟨y,sy,hy,q,out⟩ := f.pureExit p ij
  obtain ⟨v,fv,hv⟩ := f.full j
  have ey : Exits M e k u j y :=
    ⟨by omega,f.side_ne sy,v,f.ordinary fv,hv,out _ fv hv⟩
  have xy := si.2 hx ex ey ((q _ (sub (by simp) ex.2.1)).mpr hx)
  obtain ⟨t,rt,miss⟩ := block _ (.inl ex)
  have := miss y (.inl ey)
  have := miss e (.inr rfl)
  have := bi hx ex
  have := si.1
  unfold Red at *
  omega

include proper s in
/-- A pure r targeting j exits in the reverse direction to j. Bracketing
it with e forces a reverse exit with the forbidden sign at an i point. -/
theorem last (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (pi : c.profile u r i) (pj : c.profile u r j) (hi : c.profile (!u) r i)
    (si : Sign M e k u i j d) (sj : Sign M e k u j i d) (ti : Sign M e k (!u) i j a)
    (bi : Bad M e k u i j d) (bj : Bad M e k (!u) j i a) : False := by
  have ⟨b,sb,hb,q⟩ := pj
  have ej := (c.pureWays proper ij ir jr sb hb q).2
  obtain ⟨t,bt,et⟩ := bracket M ti.1 (blue u) ej.2.1
  have ot : t ≠ e := by
    rintro rfl
    rw [M.L_self] at et
    have := blue u
    omega
  have nt := proper ej.2.1 ot (bt.symm ▸ ti.1)
  have nj : k t ≠ j := fun h ↦
    c.noExit proper s ij ir jr pi pj hi si sj ti bi bj ot h et
  have ht : k t = i := by omega
  have exit := (eitherWay proper u ot nj).resolve_left fun h ↦
    rb (reverseRed M ((bi ht h).symm ▸ rr si.1)) (blue u) et
  have tb := rev ti.1 bt
  have := ti.2 ht exit ej (tb.symm ▸ rr ti.1)
  have := ti.1
  unfold Red at *
  omega

end Cut
end RACatalog.S0N2.RA79.OffPoint
