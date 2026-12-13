/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OffLast

/-! # A whole exit class needs the exceptional point -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OffPoint
open Deletion

variable {X : Type*} {M : code.Rep X} {e : X} {k : X → Fin 3}
  {u : Bool} {i j r : Fin 3} {d a : ℕ} {x : X}

namespace Cut
variable (c : Cut M e k) (proper : OffPoint M e k) (s : c.Stable)

include proper in
private theorem sideBad (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (profiles : ∀ v x y, c.profile v x y ↔ x = r ∧ (y = i ∨ y = j))
    (si : Sign M e k u i j d) (sj : Sign M e k u j i d)
    (nj : ¬ Bad M e k u j i d) (sx : c.Side u x) (hx : k x = i)
    (ex : Exits M e k u j x) : M.L x e = 3 - d := by
  by_contra nx
  apply nj
  intro y hy ey
  by_contra ny
  obtain ⟨w,wx,wy⟩ := pred (M := M) u x y
  by_cases ow : w = e
  · subst w
    rcases sx e c.mem with red | inv
    · exact rb red (blue u) wx
    · cases u <;> simp [flow] at inv wx <;> omega
  exact c.noPred proper ij ir jr profiles si sj hx hy ex ey nx ny ow wx wy

include proper in
/-- A neighbour with the other sign cannot be pure in the enlarged cut.
Hence it has the other mixed colour in the original cut. -/
private theorem otherMixed (two : Two M e k) (ij : i ≠ j) (jr : j ≠ r)
    (profiles : ∀ v x y, c.profile v x y ↔ x = r ∧ (y = i ∨ y = j))
    (si : Sign M e k u i j d) (hx : k x = i) (ex : Exits M e k u j x) :
    ∃ y, c.Side u y ∧ k y = j ∧ Mixed M k c.F y ∧ Red (M.L x y) := by
  classical
  obtain ⟨f,sub,inc⟩ := cutExists proper two (insert x c.G)
  have cg : c.G ⊆ f.G := (Finset.subset_insert _ _).trans inc
  have cf : c.F ⊆ f.F := fun _ h ↦ sub (Finset.mem_insert_of_mem (c.sub h)) (c.ordinary h)
  have down {v z} (sz : f.Side v z) : c.Side v z := fun a m ↦ sz a (cg m)
  obtain ⟨y,sy,xy⟩ := f.neighbour u x (rr si.1)
  have red : Red (M.L x y) := xy.symm ▸ rr si.1
  have ne := proper ex.2.1 (f.side_ne sy) red
  have hy : k y = j := by
    rcases f.kind sy with ⟨t,_,q⟩ | ⟨_,b,z,sz,hz,q⟩
    · have eq := (q x (sub (Finset.mem_insert_self _ _) ex.2.1)).mp red
      have p : c.profile u (k y) t := ⟨y,down sy,rfl,fun z m ↦ q z (cf m)⟩
      have ky := ((profiles _ _ _).mp p).1
      obtain ⟨z,fz,hz⟩ := f.full j
      have yz := (sy z (f.sub fz)).resolve_left fun h ↦ ij
        (hx.symm.trans (eq.trans (((q z fz).mp h).symm.trans hz)))
      have out : M.L y z = flow u := by
        cases u
        · exact flip M (.inr rfl) yz
        · exact flip M (.inl rfl) yz
      have ey : Exits M e k u j y := ⟨by omega,f.side_ne sy,z,f.ordinary fz,hz,out⟩
      have := si.2 hx ex ey red
      have := si.1
      unfold Red at *
      omega
    · have p : c.profile (!u) b (k y) := ⟨z,down sz,hz,fun w m ↦ q w (cf m)⟩
      exact (((profiles _ _ _).mp p).2.resolve_left fun h ↦ ne (hx.trans h.symm))
  refine ⟨y,down sy,hy,?_,red⟩
  rcases c.kind (down sy) with ⟨_,p,_⟩ | ⟨m,_⟩
  · exact (jr (hy.symm.trans ((profiles _ _ _).mp p).1)).elim
  · exact m

include proper in
private theorem whole (two : Two M e k) (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (profiles : ∀ v x y, c.profile v x y ↔ x = r ∧ (y = i ∨ y = j))
    (si : Sign M e k u i j d) (sj : Sign M e k u j i d) :
    Bad M e k u i j d ∨ Bad M e k u j i d := by
  by_cases ni : Bad M e k u i j d
  · exact .inl ni
  right
  by_contra nj
  have pi (v) := (profiles v r i).mpr ⟨rfl,.inl rfl⟩
  have pj := (profiles u r j).mpr ⟨rfl,.inr rfl⟩
  obtain ⟨x,sx,hx,mx⟩ := c.mixedPoint (pi (!u))
  rw [Bool.not_not] at sx
  have ex := c.mixedExit pj sx mx (by omega)
  have xe := c.sideBad proper ij ir jr profiles si sj nj sx hx ex
  obtain ⟨y,sy,hy,my,xy⟩ := c.otherMixed proper two ij jr profiles si hx ex
  have ey := c.mixedExit (pi u) sy my (by omega)
  have ye := c.sideBad proper ij.symm jr ir (by simpa only [or_comm] using profiles)
    sj si ni sy hy ey
  exact sameRed M (xe.symm ▸ rr si.1) (xe.trans ye.symm) xy

include proper in
private theorem oppositeBad (ij : i ≠ j) (si : Sign M e k u i j d)
    (ti : Sign M e k (!u) i j a) (bi : Bad M e k u i j d)
    (h : Bad M e k (!u) i j a ∨ Bad M e k (!u) j i a) :
    Bad M e k (!u) j i a := by
  obtain ⟨x,ox,hx,nx⟩ := proper.blueAt i
  apply h.resolve_left
  intro hi
  rcases eitherWay proper u ox (show k x ≠ j by omega) with ex | ex
  · exact nx ((bi hx ex).symm ▸ rr si.1)
  · exact nx ((hi hx ex).symm ▸ rr ti.1)

include proper s in
private theorem notFour (two : Two M e k) (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (low : ∀ x y, c.profile u x y ↔ x = r ∧ (y = i ∨ y = j))
    (high : ∀ x y, c.profile (!u) x y ↔ x = r ∧ (y = i ∨ y = j)) : False := by
  have profiles : ∀ v x y, c.profile v x y ↔ x = r ∧ (y = i ∨ y = j) := by
    intro v
    rcases (show v = u ∨ v = !u by cases u <;> cases v <;> decide) with h | h
    · exact h.symm ▸ low
    · exact h.symm ▸ high
  have pi (v) := (profiles v r i).mpr ⟨rfl,.inl rfl⟩
  have pj (v) := (profiles v r j).mpr ⟨rfl,.inr rfl⟩
  obtain ⟨d,si,sj⟩ := c.agree proper s ij ir jr profiles u
  obtain ⟨a,ti,tj⟩ := c.agree proper s ij ir jr profiles (!u)
  have h := c.whole proper two ij ir jr profiles ti tj
  rcases c.whole proper two ij ir jr profiles si sj with bi | bj
  · exact c.last proper s ij ir jr (pi _) (pj _) (pi _) si sj ti bi
      (oppositeBad proper ij si ti bi h)
  · exact c.last proper s ij.symm jr ir (pj _) (pi _) (pj _) sj si tj bj
      (oppositeBad proper ij.symm sj tj bj h.symm)

end Cut

/-- The two-colour return condition rules out a colouring off one point. -/
theorem impossible (proper : OffPoint M e k) (two : Two M e k) : False := by
  obtain ⟨c,s⟩ := Cut.stableExists proper two
  have bad (u) (h : RA79.Cut.shapes (c.profile u) (c.profile (!u))) : False := by
    obtain ⟨i,r,j,ir,ij,rj,d⟩ := h
    rcases d with ⟨a,_⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · exact c.notAll proper s u a
    · exact c.notThree proper s ij ir rj.symm b (by simpa using a)
    · exact c.notFour proper s two ij ir rj.symm a b
  exact (c.classification proper two).elim (bad false) (bad true)

end RACatalog.S0N2.RA79.OffPoint
