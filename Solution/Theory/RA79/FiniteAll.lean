/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FiniteCycle
public import Solution.Theory.RA79.FiniteExtra
import Solution.Theory.RA79.FiniteFour

/-! # Excluding all three targets on one side after finite deletion -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OffFinite.Cut
open Deletion

variable {X : Type*} {M : code.Rep X} {E : Finset X} {k : X → Fin 3}
  {i j r : Fin 3} {x y : X} (c : Cut M E k) (proper : OffFinite M E k)
  (cuts : Cuts M E k) (s : c.Stable) (u : Bool)
  (all : ∀ t, ∃ a, c.profile u a t) (empty : ∀ a b, ¬ c.profile (!u) a b)

include proper cuts s all empty in
/-- Any exit to j forces a pure point of colour j targeting the source colour. -/
private theorem fromExit (hx : k x = i) (ex : Exits M E k u j x) : c.profile u j i := by
  classical
  obtain ⟨_,pj⟩ := all j
  obtain ⟨a,ra,miss⟩ := c.exitBlock proper s pj x ex
  obtain ⟨d,m,t⟩ := cutExists proper cuts (insert x c.G)
  have sub : c.F ⊆ d.F := fun _ h ↦ m (Finset.mem_insert_of_mem (c.sub h)) (c.ordinary h)
  have down {v z} (h : d.Side v z) : c.Side v z := fun y q ↦ h y (t (Finset.mem_insert_of_mem q))
  obtain ⟨l,sl,xl⟩ := d.neighbour u x ra
  obtain ⟨b,_,p⟩ := (d.kind sl).resolve_right fun ⟨_,z,h,sh,kh,q⟩ ↦
    empty z _ ⟨h,down sh,kh,fun w f ↦ q w (sub f)⟩
  have bi := ((p x (m (by simp) ex.2.1)).mp (xl.symm ▸ ra)).symm.trans hx
  subst b
  have hl : k l = j := by
    by_contra n
    obtain ⟨z,fz,hz⟩ := d.full j
    have a := (sl z (d.sub fz)).resolve_left fun r ↦
      ex.1 (hx.trans (((p z fz).mp r).symm.trans hz))
    have lz : M.L l z = flow u := by
      cases u
      · exact flip M (.inr rfl) a
      · exact flip M (.inl rfl) a
    exact miss l ⟨n,d.side_ne sl,z,d.ordinary fz,hz,lz⟩ xl
  exact ⟨l,down sl,hl,fun w f ↦ p w (sub f)⟩

include proper cuts s all empty in
private theorem turn (ir : i ≠ r) (jr : j ≠ r) (p : c.profile u j i) :
    c.profile u r j := by
  obtain ⟨l,h,a,_,b⟩ := c.pureExit p ir
  obtain ⟨x,m,e⟩ := c.full r
  exact c.fromExit proper cuts s u all empty a ⟨a ▸ jr,c.side_ne h,x,c.ordinary m,e,b _ m e⟩

include proper cuts s all empty in
private theorem every (ij : i ≠ j) : c.profile u j i := by
  classical
  obtain ⟨r,ir,jr⟩ := (show ∀ i j : Fin 3, ∃ r, i ≠ r ∧ j ≠ r by decide) i j
  obtain ⟨z,_⟩ := c.full i
  have : Nonempty X := ⟨z⟩
  by_contra n
  have absent {a b} (h : ¬ c.profile u b a) (ab : a ≠ b) : Missing M E k u a b :=
    ⟨E,Finset.Subset.rfl,fun _ y ox oy hx hy xy ↦
      h (c.fromExit proper cuts s u all empty hx
        ⟨fun q ↦ ab (hx.symm.trans q),ox,y,oy,hy,xy⟩)⟩
  have nr : ¬ c.profile u i r := fun h ↦ n (c.turn proper cuts s u all empty jr.symm ij h)
  have nj : ¬ c.profile u r j := fun h ↦ nr (c.turn proper cuts s u all empty ij.symm ir.symm h)
  exact proper.noCycle u ij ir jr (absent n ij) (absent nj jr) (absent nr ir.symm)

include proper cuts s empty in
/-- The opposite of an existing internal sign stays missing even in an
exit block enlarged by one exceptional vertex. -/
private theorem blocked (jr : j ≠ r) (ex : Exits M E k u j x)
    (hx : k x = i) (p : c.profile u r i) (pj : c.profile u r j) :
    ∃ a, Red a ∧ ∀ t, M.L x t = a →
      (∃ y, y ∉ E ∧ k y = j ∧ Red (M.L t y)) →
      ∀ z, z ∉ E → k z = j → M.L t z ≠ flow u := by
  classical
  obtain ⟨d,sub,h⟩ := s _ _ _ p {x}
  have ij : i ≠ j := fun q ↦ ex.1 (hx.trans q)
  obtain ⟨l,sl,hl,q,out⟩ := d.pureExit h ij
  obtain ⟨v,m,hv⟩ := d.full j
  have el : Exits M E k u j l :=
    ⟨by omega,d.side_ne sl,v,d.ordinary m,hv,out _ m hv⟩
  have xl := (q x (sub (by simp) ex.2.1)).mpr hx
  refine ⟨_,rr xl,fun t xt w z oz hz tz ↦ ?_⟩
  obtain ⟨y,oy,hy,ty⟩ := w
  have no {A} (b : Block M A) (ax : A x) (al : A l) (at' : A t) : False := by
    obtain ⟨a,ra,n⟩ := b x ax
    have := n l al
    have := n t at'
    unfold Red at *
    omega
  by_cases ot : t ∈ E
  · exact no (c.exitExtra proper cuts u empty ot oy hy ty oz hz tz)
      (.inl ex) (.inl el) (.inr rfl)
  have ne := proper ot oy ty
  exact no (c.exitBlock proper s pj) ex el ⟨by omega,ot,z,oz,hz,tz⟩

include proper cuts s all empty in
/-- A common red neighbour can miss forward contacts to two colours.
Common blue successors then force both red signs inside the third exit block. -/
theorem notAll : False := by
  classical
  let i : Fin 3 := 0
  let j : Fin 3 := 1
  let r : Fin 3 := 2
  have ij : i ≠ j := by decide
  have ir : i ≠ r := by decide
  have jr : j ≠ r := by decide
  have full := fun {a b : Fin 3} (h : a ≠ b) ↦ c.every proper cuts s u all empty h
  obtain ⟨y,sy,hy,_,out⟩ := c.pureExit (full jr.symm) ir.symm
  obtain ⟨v,fv,hv⟩ := c.full i
  have oy := c.side_ne sy
  have ey : Exits M E k u i y := ⟨by omega,oy,v,c.ordinary fv,hv,out _ fv hv⟩
  obtain ⟨d,sub,p⟩ := s _ _ _ (full ir.symm) {y}
  obtain ⟨x,sx,hx,_,out'⟩ := d.pureExit p jr.symm
  have ox := d.side_ne sx
  have xy := out' y (sub (by simp) oy) hy
  have ex : Exits M E k u j x := ⟨by omega,ox,y,oy,hy,xy⟩
  obtain ⟨a,ra,m⟩ := c.blocked proper cuts s u empty jr ex hx (full ir) (full jr)
  obtain ⟨b,rb,n⟩ := c.blocked proper cuts s u empty ir ey hy (full jr) (full ir)
  have ne : x ≠ y := fun e ↦ ij (hx.symm.trans ((congrArg k e).trans hy))
  obtain ⟨t,xt,yt⟩ := Deletion.both ra rb ne (by rw [xy]; have := blue u; unfold Red; omega)
  have stopJ := m t xt ⟨y,oy,hy,reverseRed M (yt.symm ▸ rb)⟩
  have stopI := n t yt ⟨x,ox,hx,reverseRed M (xt.symm ▸ ra)⟩
  obtain ⟨l,sl,hl,q,o⟩ := c.pureExit (full ij) ir
  obtain ⟨z,fz,hz⟩ := c.full r
  have el : Exits M E k u r l := ⟨by omega,c.side_ne sl,z,c.ordinary fz,hz,o _ fz hz⟩
  obtain ⟨a,ra,miss⟩ := c.exitBlock proper s (full ir.symm) l el
  obtain ⟨h,sh,lh⟩ := c.neighbour (!u) l ra
  have hi := (c.pureLink sl sh q).mp (lh.symm ▸ ra)
  obtain ⟨w,wh,wt⟩ := OffFinite.pred (M := M) (!u) h t
  have hw : M.L h w = flow u := by simpa using back wh
  have tw : M.L t w = flow u := by simpa using back wt
  have ow : w ∉ E := by
    intro f
    have := sh w (c.mem f)
    cases u <;> simp [flow, Red] at this wh <;> omega
  have ni : k w ≠ i := fun e ↦ stopI _ ow e tw
  have nj : k w ≠ j := fun e ↦ stopJ _ ow e tw
  exact miss h ⟨by omega,c.side_ne sh,w,ow,by omega,hw⟩ lh

end RACatalog.S0N2.RA79.OffFinite.Cut
