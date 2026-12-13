/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution.Theory.RA79.OffExits
import Solution.Theory.RA79.Overlaps

/-! # Agreement of the two exit signs in the four-profile case of 79₈₃ -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OffPoint
open Deletion

variable {X : Type*} {M : code.Rep X} {e : X} {k : X → Fin 3}
  {u : Bool} {i j r : Fin 3} {x y w : X} {d a : ℕ}

/-- All red edges in the exit block for j at points of colour i have sign d. -/
def Sign (M : code.Rep X) (e : X) (k : X → Fin 3) (u : Bool) (i j : Fin 3) (d : ℕ) :=
  Red d ∧ ∀ ⦃x y⦄, k x = i → Exits M e k u j x → Exits M e k u j y →
    Red (M.L x y) → M.L x y = d

theorem pred (u : Bool) (x y : X) : ∃ w, M.L w x = flow u ∧ M.L w y = flow u := by
  have val : ∀ a : Fin 5, code.cyc (flow (!u)) (flow u) a = true := by
    cases u <;> decide +kernel
  obtain ⟨w,xw,wy⟩ := M.wit x y (flow (!u)) (flow u)
    (by cases u <;> decide) (by cases u <;> decide) (val ⟨_,M.lt _ _⟩)
  exact ⟨w,by simpa using (back (u := !u) xw),wy⟩

variable (c : Cut M e k) (proper : OffPoint M e k)

include proper in
/-- On a blue comparison both missing signs must be supplied by e. -/
theorem badPair (ij : i ≠ j) (si : Sign M e k u i j d) (sj : Sign M e k u j i a)
    (hx : k x = i) (hy : k y = j) (ex : Exits M e k u j x) (ey : Exits M e k u i y)
    (nr : ¬ Red (M.L x y)) : M.L x e = 3 - d ∧ M.L y e = 3 - a := by
  have ne : x ≠ y := fun h ↦ ij (hx.symm.trans ((congrArg k h).trans hy))
  obtain ⟨z,xz,yz⟩ := both (rr si.1) (rr sj.1) ne nr
  by_cases oz : z = e
  · exact oz ▸ And.intro xz yz
  have rx : Red (M.L x z) := xz.symm ▸ rr si.1
  have ry : Red (M.L y z) := yz.symm ▸ rr sj.1
  have nx := proper ex.2.1 oz rx
  have ny := proper ey.2.1 oz ry
  rcases eitherExit proper oz (by omega) (by omega) ij u with ei | ej
  · have := sj.2 hy ey ei ry
    have := sj.1
    unfold Red at *
    omega
  · have := si.2 hx ex ej rx
    have := si.1
    unfold Red at *
    omega

namespace Cut
variable (s : c.Stable)

private theorem uniform {A : X → Prop} (b : Block M A) (hx : A x) (hy : A y)
    (hw : A w) (xy : Red (M.L x y)) (xw : Red (M.L x w)) : M.L x y = M.L x w := by
  obtain ⟨d,rd,miss⟩ := b x hx
  have := miss y hy
  have := miss w hw
  unfold Red at *
  omega

include proper s in
private theorem signExists (ij : i ≠ j) (jr : j ≠ r)
    (pi : c.profile u r i) (pj : c.profile u r j) :
    ∃ d, Sign M e k u i j d := by
  classical
  have b := c.exitBlock proper s pj
  by_cases h : ∃ x y, k x = i ∧ Exits M e k u j x ∧ Exits M e k u j y ∧ Red (M.L x y)
  · obtain ⟨x,y,hx,ex,ey,xy⟩ := h
    refine ⟨_,xy,?_⟩
    intro z t hz ez et zt
    obtain ⟨f,sub,p⟩ := s _ _ _ pi {x,z}
    obtain ⟨v,sv,hv,q,out⟩ := f.pureExit p ij
    obtain ⟨w,fw,hw⟩ := f.full j
    have ev : Exits M e k u j v := ⟨by omega,f.side_ne sv,w,f.ordinary fw,hw,out _ fw hw⟩
    have xv := (q x (sub (by simp) ex.2.1)).mpr hx
    have zv := (q z (sub (by simp) ez.2.1)).mpr hz
    have eq := uniform b ev ez ex (reverseRed M zv) (reverseRed M xv)
    have same : M.L z v = M.L x v := by
      rw [M.L_conv sound.lawful v z,M.L_conv sound.lawful v x,eq]
    exact (uniform b ez et ev zt zv).trans (same.trans (uniform b ex ev ey xv xy))
  exact ⟨1,.inl rfl,fun x y hx ex ey xy ↦ (h ⟨x,y,hx,ex,ey,xy⟩).elim⟩

include proper in
/-- With equal signs a double exit would see just one sign on this side. -/
theorem noDouble (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (profiles : ∀ v x y, c.profile v x y ↔ x = r ∧ (y = i ∨ y = j))
    (si : Sign M e k u i j d) (sj : Sign M e k u j i d)
    (wi : Exits M e k u i w) (wj : Exits M e k u j w) : False := by
  have ni := wi.1
  have nj := wj.1
  have hw : k w = r := by omega
  obtain ⟨z,sz,wz⟩ := c.neighbour u w si.1
  have zw := rev si.1 wz
  have red : Red (M.L z w) := zw.symm ▸ rr si.1
  have eq : M.L z w = d := by
    rcases c.kind sz with ⟨t,p,_⟩ | ⟨m,t,p⟩
    · exact (proper (c.side_ne sz) wi.2.1 red (((profiles _ _ _).mp p).1.trans hw.symm)).elim
    rcases ((profiles _ _ _).mp p).2 with h | h
    · have pj := (profiles u r j).mpr ⟨rfl,.inr rfl⟩
      exact si.2 h (c.mixedExit pj sz m (by omega)) wj red
    · have pi := (profiles u r i).mpr ⟨rfl,.inl rfl⟩
      exact sj.2 h (c.mixedExit pi sz m (by omega)) wi red
  have := si.1
  unfold Red at *
  omega

include proper in
/-- Two nonbad points in opposite classes have no ordinary common predecessor. -/
theorem noPred (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (profiles : ∀ v x y, c.profile v x y ↔ x = r ∧ (y = i ∨ y = j))
    (si : Sign M e k u i j d) (sj : Sign M e k u j i d)
    (hx : k x = i) (hy : k y = j) (ex : Exits M e k u j x) (ey : Exits M e k u i y)
    (nx : M.L x e ≠ 3 - d) (ny : M.L y e ≠ 3 - d)
    (ow : w ≠ e) (wx : M.L w x = flow u) (wy : M.L w y = flow u) : False := by
  have wi (h : k w ≠ i) : Exits M e k u i w := ⟨h,ow,x,ex.2.1,hx,wx⟩
  have wj (h : k w ≠ j) : Exits M e k u j w := ⟨h,ow,y,ey.2.1,hy,wy⟩
  by_cases hi : k w = i
  · exact ny (badPair proper ij si sj hi hy (wj (by omega)) ey
      (fun a ↦ rb a (blue u) wy)).2
  by_cases hj : k w = j
  · exact nx (badPair proper ij.symm sj si hj hx (wi hi) ex
      (fun a ↦ rb a (blue u) wx)).2
  exact c.noDouble proper ij ir jr profiles si sj (wi hi) (wj hj)

include proper s in
private theorem different (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (hi : c.profile (!u) r i) (hj : c.profile (!u) r j)
    (si : Sign M e k u i j d) (sj : Sign M e k u j i a) (ne : d ≠ a)
    (hx : k x = i) (ex : Exits M e k u j x) : Red (M.L x e) := by
  classical
  obtain ⟨f,sub,p⟩ := s _ _ _ hj {x}
  obtain ⟨h,sh,kh,_,out⟩ := f.pureExit p ij.symm
  have oh := f.side_ne sh
  have xh : M.L x h = flow u := by
    simpa using back (u := !u) (out x (sub (by simp) ex.2.1) hx)
  have eh : Exits M e k (!u) i h := ⟨by omega,oh,x,ex.2.1,hx,back xh⟩
  obtain ⟨v,xv,nv,hv⟩ := outsideBlock M (c.exitBlock proper s hi) eh
    (xh.symm ▸ blue u) si.1
  by_contra no
  have rx : Red (M.L x v) := xv.symm ▸ si.1
  have ov : v ≠ e := fun h ↦ no (h ▸ rx)
  have n₁ := proper ex.2.1 ov rx
  have n₂ := proper oh ov hv
  have kv : k v = j := by omega
  have ev := (eitherWay proper u ov (show k v ≠ i by omega)).resolve_right nv
  obtain ⟨t,vt,tx⟩ := Deletion.complete si.1 xv
  have xt := rev si.1 tx
  have rt : Red (M.L x t) := xt.symm ▸ rr si.1
  have rv : Red (M.L v t) := vt.symm ▸ si.1
  have ot : t ≠ e := fun h ↦ no (h ▸ rt)
  have nt := proper ex.2.1 ot rt
  have mt := proper ov ot rv
  rcases eitherExit proper ot (by omega) (by omega) ij u with ei | ej
  · exact ne (vt.symm.trans (sj.2 kv ev ei rv))
  · have := si.2 hx ex ej rt
    have := si.1
    unfold Red at *
    omega

end Cut

include proper in
/-- Each colour has a blue contact with the exceptional point. -/
theorem blueAt (i : Fin 3) : ∃ x, x ≠ e ∧ k x = i ∧ ¬ Red (M.L x e) := by
  by_contra! all
  obtain ⟨x,ex,_⟩ := extreme M (.inl rfl) (.inl rfl) e ∅
  obtain ⟨y,xy,ye⟩ := Deletion.complete (.inl rfl) ex
  have ox : x ≠ e := by rintro rfl; rw [M.L_self] at ex; contradiction
  have oy : y ≠ e := by rintro rfl; rw [M.L_self] at ye; contradiction
  have hit : ∃ z, z ≠ e ∧ k z ≠ i ∧ Red (M.L z e) := by
    by_cases h : k x = i
    · exact ⟨y,oy,fun a ↦ proper ox oy (.inl xy) (h.trans a.symm),.inl ye⟩
    exact ⟨x,ox,h,reverseRed M (.inl ex)⟩
  obtain ⟨z,oz,nz,ze⟩ := hit
  obtain ⟨d,rd,miss⟩ := neighbourhood M e z ze
  obtain ⟨t,ot,ht,zt⟩ := proper.signed oz nz rd
  exact miss t (all t ot ht) zt

namespace Cut
variable (s : c.Stable)

include proper s in
/-- In either orientation the exit classes have the same sign. -/
theorem agree (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (profiles : ∀ v x y, c.profile v x y ↔ x = r ∧ (y = i ∨ y = j)) (u : Bool) :
    ∃ d, Sign M e k u i j d ∧ Sign M e k u j i d := by
  have pi (v) := (profiles v r i).mpr ⟨rfl,.inl rfl⟩
  have pj (v) := (profiles v r j).mpr ⟨rfl,.inr rfl⟩
  obtain ⟨d,si⟩ := c.signExists proper s ij jr (pi u) (pj u)
  obtain ⟨a,sj⟩ := c.signExists proper s ij.symm ir (pj u) (pi u)
  by_cases ne : d = a
  · exact ⟨d,si,ne.symm ▸ sj⟩
  exfalso
  -- Each blue contact of e in either colour must exit in reverse.
  have left {x} (ox : x ≠ e) (hx : k x = i) (nx : ¬ Red (M.L x e)) :
      Exits M e k (!u) j x :=
    (eitherWay proper u ox (by omega : k x ≠ j)).resolve_left fun ex ↦
      nx (c.different proper s ij ir jr (pi _) (pj _) si sj ne hx ex)
  have right {y} (oy : y ≠ e) (hy : k y = j) (ny : ¬ Red (M.L y e)) :
      Exits M e k (!u) i y :=
    (eitherWay proper u oy (by omega : k y ≠ i)).resolve_left fun ey ↦
      ny (c.different proper s ij.symm jr ir (pj _) (pi _) sj si (Ne.symm ne) hy ey)
  obtain ⟨x,ox,hx,nx⟩ := proper.blueAt i
  obtain ⟨y,oy,hy,ny⟩ := proper.blueAt j
  obtain ⟨b,ti⟩ := c.signExists proper s ij jr (pi (!u)) (pj _)
  obtain ⟨f,tj⟩ := c.signExists proper s ij.symm ir (pj (!u)) (pi _)
  have eq : b = f := by
    by_contra diff
    exact nx (c.different proper s ij ir jr (pi _) (pj _) ti tj diff hx (left ox hx nx))
  subst f
  -- A common predecessor in reverse must be e.
  have force {v z} (ov : v ≠ e) (hv : k v = i) (nv : ¬ Red (M.L v e))
      (oz : z ≠ e) (hz : k z = j) (nz : ¬ Red (M.L z e)) :
      M.L e v = flow (!u) ∧ M.L e z = flow (!u) := by
    obtain ⟨w,wv,wz⟩ := pred (M := M) (!u) v z
    by_cases ow : w = e
    · exact ow ▸ And.intro wv wz
    exact (c.noPred proper ij ir jr profiles ti tj hv hz (left ov hv nv) (right oz hz nz)
      (fun h ↦ nv (h.symm ▸ rr ti.1)) (fun h ↦ nz (h.symm ▸ rr tj.1)) ow wv wz).elim
  obtain ⟨z,ez,out⟩ := blueOutside M (blue u) (proper.mono r) e
  have oz : z ≠ e := by
    rintro rfl
    rw [M.L_self] at ez
    have := blue u
    omega
  have rz : k z ≠ r := fun h ↦ out ⟨oz,h⟩
  have nz : ¬ Red (M.L z e) := fun h ↦ rb (reverseRed M h) (blue u) ez
  have inv : M.L e z = flow (!u) := by
    by_cases hz : k z = i
    · exact (force oz hz nz oy hy ny).1
    exact (force ox hx nx oz (by omega) nz).2
  cases u <;> simp [flow] at ez inv <;> omega

end Cut
end RACatalog.S0N2.RA79.OffPoint
