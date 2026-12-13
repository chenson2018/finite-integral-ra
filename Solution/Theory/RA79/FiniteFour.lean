/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution.Theory.RA79.FiniteExits
import Solution.Theory.RA79.Overlaps

/-! # Excluding four profiles after a finite deletion in the red graph of 79₈₃ -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OffFinite
open Deletion

variable {X : Type*} {M : code.Rep X} {E : Finset X} {k : X → Fin 3}
  {u : Bool} {i j r : Fin 3} {x y w : X} {d a : ℕ}

/-- All red edges in the exit block for j at points of colour i have sign d. -/
def Sign (M : code.Rep X) (E : Finset X) (k : X → Fin 3) (u : Bool) (i j : Fin 3) (d : ℕ) :=
  Red d ∧ ∀ ⦃x y⦄, k x = i → Exits M E k u j x → Exits M E k u j y →
    Red (M.L x y) → M.L x y = d

theorem pred (u : Bool) (x y : X) : ∃ w, M.L w x = flow u ∧ M.L w y = flow u := by
  have val : ∀ a : Fin 5, code.cyc (flow (!u)) (flow u) a = true := by
    cases u <;> decide +kernel
  obtain ⟨w,xw,wy⟩ := M.wit x y (flow (!u)) (flow u)
    (by cases u <;> decide) (by cases u <;> decide) (val ⟨_,M.lt _ _⟩)
  exact ⟨w,by simpa using (back (u := !u) xw),wy⟩

variable (c : Cut M E k) (proper : OffFinite M E k)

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
    ∃ d, Sign M E k u i j d := by
  classical
  have b := c.exitBlock proper s pj
  by_cases h : ∃ x y, k x = i ∧ Exits M E k u j x ∧ Exits M E k u j y ∧ Red (M.L x y)
  · obtain ⟨x,y,hx,ex,ey,xy⟩ := h
    refine ⟨_,xy,?_⟩
    intro z t hz ez et zt
    obtain ⟨f,sub,p⟩ := s _ _ _ pi {x,z}
    obtain ⟨v,sv,hv,q,out⟩ := f.pureExit p ij
    obtain ⟨w,fw,hw⟩ := f.full j
    have ev : Exits M E k u j v := ⟨by omega,f.side_ne sv,w,f.ordinary fw,hw,out _ fw hw⟩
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
    (si : Sign M E k u i j d) (sj : Sign M E k u j i d)
    (wi : Exits M E k u i w) (wj : Exits M E k u j w) : False := by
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

/-- Record all exit directions and the labels on a fixed finite test. -/
private theorem representatives (M : code.Rep X) (E : Finset X) (k : X → Fin 3)
    (F : Finset X) :
    ∃ T : Finset X, ∀ p, ∃ q ∈ T, (∀ z ∈ F, M.L p z = M.L q z) ∧
      ∀ u i, Exits M E k u i p ↔ Exits M E k u i q := by
  classical
  let f (p : X) : (F → Fin 5) × (Bool → Fin 3 → Bool) :=
    (fun z ↦ ⟨_,M.lt p z⟩,fun u i ↦ decide (Exits M E k u i p))
  choose z eq using (fun u : Set.range f ↦ u.property)
  refine ⟨Finset.univ.image z,fun p ↦ ?_⟩
  let u : Set.range f := ⟨f p,p,rfl⟩
  refine ⟨z u,Finset.mem_image_of_mem _ (Finset.mem_univ u),?_,?_⟩
  · intro t ft
    exact congrArg Fin.val (congrFun (congrArg Prod.fst (eq u).symm) ⟨t,ft⟩)
  · intro a b
    have h : f p = f (z u) := (eq u).symm
    simpa [f] using congrFun (congrFun (congrArg Prod.snd h) a) b

include proper s in
/-- A low mixed point sees both signs among high pure points targeting
its own colour. All these pure points exit backwards to the other target. -/
private theorem noReverse (ij : i ≠ j) (jr : j ≠ r)
    (profiles : ∀ v x y, c.profile v x y ↔ x = r ∧ (y = i ∨ y = j))
    (sx : c.Side false x) (hx : k x = i) (mx : Mixed M k c.F x) :
    ¬ Exits M E k true j x := by
  intro ex
  obtain ⟨b,rb,miss⟩ := c.exitBlock proper s
    ((profiles true r j).mpr ⟨rfl,.inr rfl⟩) x ex
  obtain ⟨y,sy,xy⟩ := c.neighbour true x rb
  have q := ((c.link sx sy).mp (xy.symm ▸ rb)).resolve_left fun h ↦ exclusive M h.2 mx
  have hy := ((profiles true (k y) (k x)).mp ⟨y,sy,rfl,q.2⟩).1
  obtain ⟨z,fz,hz⟩ := c.full j
  have zy := (sy z (c.sub fz)).resolve_left fun h ↦ ij
    (hx.symm.trans (((q.2 z fz).mp h).symm.trans hz))
  exact miss y ⟨by omega,c.side_ne sy,z,c.ordinary fz,hz,flip M (.inl rfl) zy⟩ xy

include s in
private theorem lowOver (ir : i ≠ r) (hi : c.profile true r i)
    (source : ∀ a b, c.profile false a b → a = r) (T : Finset X) :
    ∃ x, c.Side false x ∧ k x = i ∧ Mixed M k c.F x ∧ Extreme M T 4 x := by
  classical
  obtain ⟨f,sub,p⟩ := s _ _ _ hi (c.G ∪ T)
  obtain ⟨x,sx,hx,_⟩ := f.mixedPoint p
  have low : Extreme M (c.G ∪ T) 4 x := by
    intro z m
    by_cases o : z ∈ E
    · exact sx z (f.mem o)
    exact sx z (f.sub (sub m o))
  have l : c.Side false x := fun z m ↦ low z (Finset.mem_union_left _ m)
  refine ⟨x,l,hx,?_,fun z m ↦ low z (Finset.mem_union_right _ m)⟩
  exact ((c.kind l).resolve_left fun ⟨_,h,_⟩ ↦ ir (hx.symm.trans (source _ _ h))).1

private theorem incompatible {p q z : X} (pz : M.L p z = 1) (zq : M.L z q = 1)
    (b : Block M (Exits M E k u i)) (ep : Exits M E k u i p)
    (eq : Exits M E k u i q) (ez : Exits M E k u i z) : False := by
  have zp := rev (.inl rfl) pz
  have := uniform b ez ep eq (.inr zp) (.inl zq)
  omega

include proper s in
private theorem splitDouble {p q : X} (ne : p ≠ q) (hp : k p = r) (hq : k q = r)
    (ij : i ≠ j)
    (pi : ∀ u, c.profile u r i) (pj : ∀ u, c.profile u r j)
    (ei : ∀ u, Exits M E k u i p ∧ Exits M E k u i q)
    (ej : ∀ u, Exits M E k u j p ∧ Exits M E k u j q)
    (F : Finset X) (sub : E ⊆ F) (same : ∀ z ∈ F, M.L p z = M.L q z)
    (contact : ∀ ⦃x⦄, x ∉ F → ∀ i, k x ≠ i →
      ∃ y, y ∉ E ∧ k y = i ∧ ¬ Red (M.L x y)) : False := by
  have op := (ei false).1.2.1
  have oq := (ei false).2.2.1
  obtain ⟨z,pz,zq⟩ := redPath M (.inl rfl) ne fun h ↦
    proper op oq (.inl h) (hp.trans hq.symm)
  have oz : z ∉ F := by
    intro m
    have := same z m
    have := rev (.inl rfl) zq
    omega
  have oe : z ∉ E := fun m ↦ oz (sub m)
  have either {t} (n : k z ≠ t) : ∃ u, Exits M E k u t z := by
    obtain ⟨y,oy,hy,h⟩ := contact oz t n
    have nz : M.L z y ≠ 0 := fun e ↦ n ((congrArg k ((M.eq_zero_iff _ _).mp e)).trans hy)
    have lt : M.L z y < 5 := M.lt _ _
    unfold Red at h
    rcases (show M.L z y = 3 ∨ M.L z y = 4 by omega) with e | e
    · exact ⟨false,n,oe,y,oy,hy,e⟩
    · exact ⟨true,n,oe,y,oy,hy,e⟩
  by_cases h : k z = i
  · obtain ⟨u,e⟩ := either (show k z ≠ j by omega)
    exact incompatible pz zq (c.exitBlock proper s (pj u)) (ej u).1 (ej u).2 e
  obtain ⟨u,e⟩ := either h
  exact incompatible pz zq (c.exitBlock proper s (pi u)) (ei u).1 (ei u).2 e

include proper in
private theorem missingReverse {p q : X} (ne : p ≠ q) (hp : k p = r)
    (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (si : Sign M E k false i j d) (sj : Sign M E k false j i a) (diff : d ≠ a)
    (same : ∀ z ∈ E, M.L p z = M.L q z)
    (ep : Exits M E k false i p) (ei : Exits M E k false i q)
    (ej : Exits M E k false j q)
    (np : ¬ Exits M E k true j p) (nq : ¬ Exits M E k true j q)
    (hy : k y = j) (ey : Exits M E k false i y)
    (py : M.L p y = 3) (low : Red (M.L q y) ∨ M.L q y = 4) : False := by
  have qy := low.resolve_right fun h ↦ nq ⟨ej.1,ei.2.1,y,ey.2.1,hy,h⟩
  have yq := sj.2 hy ey ei (reverseRed M qy)
  obtain ⟨v,qv,pv⟩ := bracket M (rr sj.1) (.inr rfl) ne.symm
  have ov : v ∉ E := by
    intro m
    have := same v m
    have := rr sj.1
    unfold Red at *
    omega
  have vp : M.L v p = 3 := flip M (.inr rfl) pv
  have vq : M.L v q = a := by
    have := rev (rr sj.1) qv
    have := sj.1
    unfold Red at *
    omega
  have vr := proper ov ei.2.1 (vq.symm ▸ sj.1)
  have vj : k v ≠ j := fun h ↦ np ⟨by omega,ep.2.1,v,ov,h,pv⟩
  have qi := ei.1
  have qj := ej.1
  have vi : k v = i := by omega
  have vy := step M (.inl rfl) vp py (sameRed M (vq.symm ▸ sj.1) (vq.trans yq.symm))
  exact diff ((si.2 vi ⟨vj,ov,y,ey.2.1,hy,vy⟩ ej (vq.symm ▸ sj.1)).symm.trans vq)

include proper s in
/-- The two low mixed points are chosen below a representative of every
possible pattern of exit directions and labels on the finite test. Their
common predecessor cannot share its pattern with its representative. -/
theorem notFour (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (profiles : ∀ v x y, c.profile v x y ↔ x = r ∧ (y = i ∨ y = j)) : False := by
  have pi (u) := (profiles u r i).mpr ⟨rfl,.inl rfl⟩
  have pj (u) := (profiles u r j).mpr ⟨rfl,.inr rfl⟩
  have source (a b) (h : c.profile false a b) := ((profiles _ _ _).mp h).1
  obtain ⟨F,sub,contact⟩ := proper.blueTest
  obtain ⟨T,rep⟩ := representatives M E k F
  obtain ⟨x,sx,hx,mx,lx⟩ := c.lowOver s ir (pi true) source T
  obtain ⟨y,sy,hy,my,ly⟩ := c.lowOver s jr (pj true) source T
  obtain ⟨p,px,py⟩ := pred (M := M) false x y
  change M.L p x = 3 at px
  change M.L p y = 3 at py
  have outside (z) (zx : M.L z x = 3) (m : Red (M.L z x) ∨ M.L z x = 4) : False := by
    unfold Red at m
    omega
  have op : p ∉ E := fun m ↦ outside _ px (sx p (c.mem m))
  have ni : k p ≠ i := fun h ↦ c.noReverse proper s ij.symm ir
    (fun v a b ↦ by rw [profiles,or_comm (a := b = i)]) sy hy my
    ⟨by omega,c.side_ne sy,p,op,h,flip M (.inl rfl) py⟩
  have nj : k p ≠ j := fun h ↦ c.noReverse proper s ij jr profiles sx hx mx
    ⟨by omega,c.side_ne sx,p,op,h,flip M (.inl rfl) px⟩
  have hp : k p = r := by omega
  have ei : Exits M E k false i p := ⟨ni,op,x,c.side_ne sx,hx,px⟩
  have ej : Exits M E k false j p := ⟨nj,op,y,c.side_ne sy,hy,py⟩
  obtain ⟨q,tq,same,eq⟩ := rep p
  have ne : p ≠ q := by
    rintro rfl
    exact outside _ px (lx _ tq)
  have qi := (eq false i).mp ei
  have qj := (eq false j).mp ej
  have hq : k q = r := by have := qi.1; have := qj.1; omega
  obtain ⟨d,si⟩ := c.signExists proper s ij jr (pi false) (pj false)
  obtain ⟨a,sj⟩ := c.signExists proper s ij.symm ir (pj false) (pi false)
  have diff : d ≠ a := by
    rintro rfl
    exact c.noDouble proper ij ir jr profiles si sj ei ej
  have old (z) (m : z ∈ E) := same z (sub m)
  by_cases ri : Exits M E k true i p
  · by_cases rj : Exits M E k true j p
    · exact c.splitDouble proper s ne hp hq ij pi pj
        (fun | false => ⟨ei,qi⟩ | true => ⟨ri,(eq true i).mp ri⟩)
        (fun | false => ⟨ej,qj⟩ | true => ⟨rj,(eq true j).mp rj⟩)
        F sub same contact
    exact missingReverse proper ne hp ij ir jr si sj diff old ei qi qj rj
      (mt (eq true j).mpr rj) hy (c.mixedExit (pi false) sy my (by omega)) py (ly q tq)
  exact missingReverse proper ne hp ij.symm jr ir sj si diff.symm old ej qj qi ri
    (mt (eq true i).mpr ri) hx (c.mixedExit (pj false) sx mx (by omega)) px (lx q tq)

end Cut
end RACatalog.S0N2.RA79.OffFinite
