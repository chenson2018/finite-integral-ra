/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.DeletionLimits

/-!
# Complementary supports on the nonisolated vertices

A pair has columns f and g. Call the sets where they are red their supports.
Every outside vertex belongs to at least one support. At a point common to
both, the two columns have opposite signs. Any red edge to a second outside
vertex then forces an impossible triangle via two more witnesses.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.Deletion.Sum
variable {X I : Type*} [LinearOrder I] {M : code.Rep X} {a b d : ℕ} {x y z : X} {S : Sum M I}

/-- A limiting column with fixed role, seen from the old vertices. -/
structure Column (S : Sum M I) (d : ℕ) (f : X → ℕ) : Prop where
  test : ∀ F : Finset X, ∃ h, S.Has h d ∧ ∀ t ∈ F, M.L t h = f t

namespace Column
variable {f g : X → ℕ} (C : S.Column d f)
include C

theorem red : Red d := by
  obtain ⟨h,u,_⟩ := C.test ∅
  exact u.red

theorem label (u : S.A x) (r : Red (f x)) : f x = d ∧ S.role x = 3-d := by
  classical
  obtain ⟨h,v,p⟩ := C.test {x}
  have e := p x (by simp)
  have q := S.roles u v.1 (e.symm ▸ r)
  rw [e,v.2] at q
  exact ⟨q.2.symm,q.2.symm ▸ q.1⟩

theorem triangle (r : Red a) (e : M.L x y = a) (p : Red (f x)) (q : Red (f y)) :
    f x = 3-a ∧ f y = a := by
  classical
  obtain ⟨h,_,t⟩ := C.test {x,y}
  rw [← t x (by simp)] at p ⊢
  rw [← t y (by simp)] at q ⊢
  exact cyc r e p q

theorem common (v : S.A y) (ry : Red (f y)) (rx : Red (f x))
    (p : Red (M.L x y)) : f x = 3-d ∧ M.L x y = d := by
  have t := C.triangle p rfl rx ry
  have m := (C.label v ry).1
  grind

theorem far (j : I) (k : Blue b) :
    ∃ t, ¬ S.A t ∧ Before b j (S.i t) ∧ ¬ Red (f t) := by
  classical
  obtain ⟨u,v,w,ou,ov,ow,iu,iv,iw,h,l⟩ := S.ray j k
  by_contra! n
  obtain ⟨z,_,m⟩ := C.test {u,v,w}
  exact noPath h l (z := w) (t := z)
    ((m u (by simp)).symm ▸ n u ou iu)
    ((m v (by simp)).symm ▸ n v ov iv)
    ((m w (by simp)).symm ▸ n w ow iw)

end Column

namespace Pair
variable (P : S.Pair b)

theorem first : S.Column P.d P.f := by
  constructor
  intro F
  obtain ⟨h,w,u,_,_,p⟩ := P.test F
  exact ⟨h,u,fun t h ↦ (p t h).1⟩
theorem second : S.Column P.e P.g := by
  constructor
  intro F
  obtain ⟨h,w,_,v,_,p⟩ := P.test F
  exact ⟨w,v,fun t h ↦ (p t h).2⟩

theorem past (o : ¬ S.A x) (n : ¬ Red (P.g x)) :
    ∀ w, M.L x w = P.g x → M.L w x = b := by
  intro w p
  have q := flip M (br P.blue) (p.trans ((P.low x o).resolve_left n))
  rwa [bd P.blue] at q

theorem cover (o : ¬ S.A x) : Red (P.f x) ∨ Red (P.g x) := by
  classical
  by_contra! n
  obtain ⟨h,w,_,_,hw,p⟩ := P.test {x}
  obtain ⟨u,v⟩ := p x (by simp)
  exact tri P.blue (u.trans ((P.high x).resolve_left n.1)) hw (P.past o n.2 w v)

def Free (x : X) := ¬ Red (P.f x) ∧ ¬ Red (P.g x)

theorem behind (u : P.Free x) (v : ¬ S.A y) (p : M.L y x = b) : Red (P.g y) := by
  classical
  by_contra n
  obtain ⟨h,w,_,_,hw,t⟩ := P.test {x,y}
  obtain ⟨r,s⟩ := t x (by simp)
  have xh := r.trans ((P.high x).resolve_left u.1)
  have xw := step M P.blue xh hw (by rw [s]; exact u.2)
  exact tri P.blue xw (P.past v n w (t y (by simp)).2) p

theorem force (o : ¬ S.A x) (r : Red a) :
    ∃ t, S.A t ∧ M.L x t = a ∧ (Red (P.f t) ∨ Red (P.g t)) := by
  obtain ⟨y,v,l,n⟩ := P.second.far (S.i x) P.blue
  have e := S.ordered o v l
  have ne : x ≠ y := by
    rintro rfl
    rw [M.L_self] at e
    have k := P.blue
    unfold Blue at k
    omega
  obtain ⟨t,f,g⟩ := bracket M r P.blue ne
  have u : S.A t := by
    by_contra out
    have m := S.ordered out v (by rw [← S.same o out (f.symm ▸ r)]; exact l)
    rw [flip M P.blue g] at m
    have k := P.blue
    unfold Blue at k
    omega
  exact ⟨t,u,f,or_iff_not_imp_left.mpr fun p ↦
    by_contra fun q ↦ n (P.behind ⟨p,q⟩ v g)⟩

end Pair

private theorem leftOverlap {f g : X → ℕ} (C : S.Column d f) (D : S.Column a g)
    (force : ∀ {z l}, ¬ S.A z → Red l →
      ∃ t, S.A t ∧ M.L z t = l ∧ (Red (f t) ∨ Red (g t)))
    (o : ¬ S.A x) (p : Red (f x)) (q : Red (g x)) :
    g x = 3-a ∧ f x = a := by
  obtain ⟨t,u,m,r|r⟩ := force o p
  · have e := (C.common u r p (m.symm ▸ p))
    have h := C.red
    unfold Red at h
    omega
  · exact ⟨(D.common u r q (m.symm ▸ p)).1,m.symm.trans (D.common u r q (m.symm ▸ p)).2⟩

private theorem overlapEdge {f g : X → ℕ} (C : S.Column d f) (D : S.Column a g)
    (force : ∀ {z l}, ¬ S.A z → Red l →
      ∃ t, S.A t ∧ M.L z t = l ∧ (Red (f t) ∨ Red (g t)))
    (cover : ∀ z, ¬ S.A z → Red (f z) ∨ Red (g z))
    (o : ¬ S.A x) (v : ¬ S.A y) (p : Red (f x)) (q : Red (g x))
    (e : Red (M.L x y)) (s : Red (f y)) : False := by
  have force' : ∀ {z l}, ¬ S.A z → Red l →
      ∃ t, S.A t ∧ M.L z t = l ∧ (Red (g t) ∨ Red (f t)) := by
    intro z l oz r
    obtain ⟨t,u,m,n⟩ := force oz r
    exact ⟨t,u,m,n.symm⟩
  obtain ⟨fx,gx⟩ := leftOverlap D C force' o q p
  obtain ⟨_,fa⟩ := leftOverlap C D force o p q
  have c := C.triangle e rfl p s
  have r := C.red
  have l : M.L x y = d := by have := rd e; omega
  obtain ⟨t,u,m,n⟩ := force v (rr r)
  have ty := rev (rr r) m
  rw [rd r] at ty
  have nt : ¬ Red (f t) := by
    intro h
    have b := C.common u h s (show Red (M.L y t) from m.symm ▸ rr r)
    unfold Red at r
    omega
  have gt := n.resolve_left nt
  have rt : S.Has t d := ⟨u,by have := D.label u gt; have := rd r; omega⟩
  have nr : ¬ Red (M.L t x) := sameRed M (ty.symm ▸ r) (ty.trans l.symm)
  obtain ⟨z,oz,tz,xz⟩ := S.outs rt o nr (rr r)
  have rz : Red (M.L x z) := xz.symm ▸ rr r
  have nz : ¬ Red (f z) := by
    intro h
    have := C.triangle (rr r) xz p h
    unfold Red at r
    omega
  have gz := (cover z oz).resolve_left nz
  have h := D.triangle r tz gt gz
  have k := D.triangle (rr r) xz q gz
  unfold Red at r
  omega

theorem Pair.disjoint (P : S.Pair b) (o : S.Active x)
    (p : Red (P.f x)) (q : Red (P.g x)) : False := by
  obtain ⟨u,y,v,e⟩ := o
  rcases P.cover v with s|s
  · exact overlapEdge P.first P.second (fun h r ↦ P.force h r)
      (fun _ h ↦ P.cover h) u v p q e s
  · refine overlapEdge P.second P.first ?_ (fun _ h ↦ (P.cover h).symm) u v q p e s
    intro z l oz r
    obtain ⟨t,m,k,n⟩ := P.force oz r
    exact ⟨t,m,k,n.symm⟩
end RACatalog.S0N2.RA79.Deletion.Sum
