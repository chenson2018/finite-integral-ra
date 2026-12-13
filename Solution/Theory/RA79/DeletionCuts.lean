/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.DeletionColumns

/-!
# Separating the cuts of two points in the deleted block

A point is free for a pair if blue to both columns. Two free points of
the first role cannot have blue cuts separated by two different pieces.
The proof needs a predecessor in a limiting support. A witness in each
sample may escape, so the argument for `predecessor` uses both columns.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.Deletion.Sum
variable {X I : Type*} [LinearOrder I] {M : code.Rep X} {a b d : ℕ} {x y z : X} {S : Sum M I}

variable {j : I}

/-- High on an entire piece, allowing red exceptions. -/
def High (S : Sum M I) (b : ℕ) (x : X) (j : I) :=
  ∀ z, ¬ S.A z → S.i z = j → ¬ Red (M.L x z) → M.L z x = b

theorem highOf (k : Blue b) (v : ¬ S.A y) (i : Before b j (S.i y)) (e : M.L y x = b) :
    S.High b x j := by
  intro z u h n
  exact step M k (S.ordered u v (h.symm ▸ i)) e fun r ↦ n (reverseRed M r)

theorem beforeOf (k : Blue b) (v : ¬ S.A y) (u : ¬ S.A z)
    (e : M.L x y = b) (f : M.L z x = b) (i : Before b (S.i y) j) :
    Before b (S.i z) j := by
  by_contra n
  have t : Before b (S.i y) (S.i z) := by unfold Before Blue at *; grind
  exact tri k e (S.ordered v u t) f

theorem Column.diff {f : X → ℕ} (C : S.Column d f) (h : S.Has x d) : ¬ Red (f x) := by
  intro p
  have t := C.label h.1 p
  have r := C.red
  have m := h.2
  unfold Red at r
  omega

namespace Pair
variable (P : S.Pair b)

theorem sample (x : X) (j : I) :
    ∃ t y, S.Has t P.d ∧ M.L x t = P.f x ∧ ¬ S.A y ∧
      Before b j (S.i y) ∧ M.L y t = b := by
  classical
  obtain ⟨y,u,i,n⟩ := P.first.far j P.blue
  obtain ⟨t,_,h,_,_,q⟩ := P.test {x,y}
  exact ⟨t,y,h,(q x (by simp)).1,u,i,
    (q y (by simp)).1.trans ((P.high y).resolve_left n)⟩

theorem support (p : P.Free x) (h : S.High b x j) (o : S.Active y)
    (e : S.i y = j) (f : Red (P.f y)) : Red (M.L x y) := by
  by_contra n
  exact P.disjoint o f (P.behind p o.1 (h _ o.1 e n))

theorem point (o : S.Active x) (m : Red (P.g x)) (r : Red a) :
    ∃ z, ¬ S.A z ∧ M.L x z = a := by
  obtain ⟨t,_,u,e,_⟩ := P.sample x (S.i x)
  obtain ⟨z,v,_,xz⟩ := S.outs u o.1
    (fun p ↦ P.disjoint o (e ▸ reverseRed M p) m) r
  exact ⟨z,v,xz⟩

private theorem extra {t} (u : S.Has t P.d) (n : P.Free t) (o : S.Active x)
    (h : S.High b t (S.i x)) (m : Red (P.g x)) (e : M.L t x = P.d) :
    P.g x = P.d := by
  obtain ⟨z,v,xz⟩ := P.point o m (rr u.red)
  have l := rev (rr u.red) xz
  rw [rd u.red] at l
  have z₁ : Red (M.L z x) := l.symm ▸ u.red
  have z₂ : Red (P.g z) := by
    rcases P.cover v with f|g
    · have q := P.support n h ⟨v,x,o.1,z₁⟩ (S.same v o.1 z₁) f
      exact (sameRed M (e.symm ▸ u.red) (e.trans l.symm) q).elim
    · exact g
  exact (P.second.triangle u.red l z₂ m).2

/-- Even for an infinite piece, each omission has a predecessor in the
limiting support. The witnesses in high samples may move. -/
theorem predecessor (o : S.Active x) (m : Red (P.g x)) :
    ∃ z, ¬ S.A z ∧ M.L z x = P.d ∧ Red (P.f z) := by
  obtain ⟨t,y,u,e,v,i,l⟩ := P.sample x (S.i x)
  obtain ⟨z,w,tz,xz⟩ := S.outs u o.1
    (fun p ↦ P.disjoint o (e ▸ reverseRed M p) m) (rr u.red)
  have zx := rev (rr u.red) xz
  rw [rd u.red] at zx
  have zr : Red (M.L z x) := zx.symm ▸ u.red
  refine ⟨z,w,zx,(P.cover w).resolve_right fun g ↦ ?_⟩
  have f := (P.second.triangle u.red zx g m).1
  have k : P.g z = P.d := by
    by_cases p : Red (P.g t)
    · exact (P.second.triangle u.red tz p g).2
    · rw [← S.same w o.1 zr] at i
      exact P.extra u ⟨P.first.diff u,p⟩ ⟨w,x,o.1,zr⟩ (highOf P.blue v i l) g tz
  have := u.red
  unfold Red at this
  omega

theorem inside {t} (u : S.Has t P.d) (n : P.Free t) (o : S.Active x)
    (h : S.High b t (S.i x)) (e : M.L t x = P.d) : Red (P.f x) := by
  refine (P.cover o.1).resolve_right fun g ↦ ?_
  obtain ⟨z,v,l,f⟩ := P.predecessor o g
  have zr : Red (M.L z x) := l.symm ▸ u.red
  have q := P.support n h ⟨v,x,o.1,zr⟩ (S.same v o.1 zr) f
  exact sameRed M (e.symm ▸ u.red) (e.trans l.symm) q

theorem separated {u v} (x₁ : S.Has x P.d) (x₂ : P.Free x) (y₁ : S.Has y P.d)
    (y₂ : P.Free y) (ou : ¬ S.A u) (ov : ¬ S.A v)
    (i : Before b (S.i u) (S.i v)) (xu : M.L x u = b) (vy : M.L v y = b) : False := by
  have ne : y ≠ x := by
    rintro rfl
    exact tri P.blue xu (S.ordered ou ov i) vy
  obtain ⟨p,yp,xp⟩ := bracket M y₁.red (br P.blue) ne
  have px := flip M (br P.blue) xp
  rw [bd P.blue] at px
  have o := y₁.out yp
  have g := P.behind x₂ o px
  have h := highOf P.blue ov (beforeOf P.blue ou o xu px i) vy
  have z : S.Active p := by
    obtain ⟨w,v,_,e⟩ := S.outs x₁ o (by rw [xp]; exact fun q ↦ rb q (br P.blue) rfl) x₁.red
    exact ⟨o,w,v,e.symm ▸ x₁.red⟩
  exact P.disjoint z (P.inside y₁ y₂ z h yp) g

theorem opposite (x : X) : P.e = 3-P.d := by
  classical
  by_cases m : P.e = P.d
  · obtain ⟨u,ou,_,n⟩ := P.second.far (S.i x) P.blue
    obtain ⟨v,ov,i,p⟩ := P.first.far (S.i u) P.blue
    obtain ⟨h,w,h₁,w₁,_,t⟩ := P.test {u,v}
    have w₂ : S.Has w P.d := m ▸ w₁
    have h₂ : S.Has h P.e := m.symm ▸ h₁
    exact (P.separated w₂ ⟨P.first.diff w₂,P.second.diff w₁⟩ h₁
      ⟨P.first.diff h₁,P.second.diff h₂⟩ ou ov i
      (P.past ou n w (t u (by simp)).2)
      ((t v (by simp)).1.trans ((P.high v).resolve_left p))).elim
  have r := P.first.red
  have s := P.second.red
  unfold Red at *
  omega

theorem freeOf {t} (u : S.Has t P.d) (g : Red (P.g x))
    (p : M.L x t = P.d) : P.Free t := by
  refine ⟨P.first.diff u,fun m ↦ ?_⟩
  have v := P.second.common u.1 m g (p.symm ▸ u.red)
  have l := P.opposite x
  have r := u.red
  unfold Red at r
  omega

include P in
theorem witness (x : X) (k : Blue a) : ∃ y, ¬ S.A y ∧ M.L x y = a := by
  classical
  obtain ⟨t,_,v,_,tw,m⟩ := P.test {x}
  -- Use a fresh point of the block for the missing red sign.
  have ne : t ≠ x := by
    intro e
    have q := (m x (by simp)).1
    have r := P.high x
    have l := P.blue
    rw [e,M.L_self] at q
    unfold Red Blue at *
    omega
  obtain ⟨y,f,g⟩ := bracket M v.red k ne
  exact ⟨y,v.out f,g⟩

theorem joint {c} (Q : S.Pair c) (e : Q.d = P.d)
    (g : Red (P.g x)) (f : Red (Q.f x)) : Q.f x = P.e ∧ P.g x = P.d := by
  suffices ∃ t, S.Has t P.d ∧ M.L x t = Q.f x ∧ Red (P.g t) by
    obtain ⟨t,u,p,q⟩ := this
    have h := P.second.common u.1 q g (p.symm ▸ f)
    have n := P.opposite x
    exact ⟨p.symm.trans h.2,h.1.trans (by rw [n,rd u.red])⟩
  by_contra! no
  obtain ⟨t,_,v,l,_⟩ := Q.sample x (S.i x)
  have u : S.Has t P.d := e ▸ v
  have n : P.Free t := ⟨P.first.diff u,no t u l⟩
  obtain ⟨y,oy,ty⟩ := P.witness t Q.blue
  obtain ⟨s,z,w,p,oz,i,zs⟩ := Q.sample x (S.i y)
  have m : S.Has s P.d := e ▸ w
  have j : P.Free s := ⟨P.first.diff m,no s m p⟩
  have cases : c = b ∨ 7-c = b := by
    have := P.blue
    have := Q.blue
    unfold Blue at *
    omega
  rcases cases with rfl | rfl
  · exact P.separated u n m j oy oz i ty zs
  · exact P.separated m j u n oz oy i.back (flip M Q.blue zs) (flip M Q.blue ty)

end Pair
end RACatalog.S0N2.RA79.Deletion.Sum
