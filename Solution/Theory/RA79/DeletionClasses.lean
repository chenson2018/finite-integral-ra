/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.DeletionCuts

/-!
# Ordinary contacts and the core

An ordinary contact at a limiting point has the red sign permitted inside
the deleted block. It belongs to every first support of that role and no
first support of the opposite role. On the remaining nonisolated vertices
each pair splits all red edges between its two supports.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.Deletion.Sum
variable {X I : Type*} [LinearOrder I] {M : code.Rep X} {a b d : ℕ} {x y z : X} {S : Sum M I}

/-- An ordinary red contact, in the sign allowed in the deleted block. -/
def Ordinary (S : Sum M I) (d : ℕ) (x : X) :=
  S.Active x ∧ ∃ b, ∃ P : S.Pair b, P.d = d ∧ P.f x = d

/-- Contacts with profiles always have the missing sign at the profile. -/
def Core (S : Sum M I) (x : X) := S.Active x ∧ ∀ d, ¬ S.Ordinary d x

theorem Active.full (o : S.Active x) (r : Red d) :
    ∃ y, S.Active y ∧ M.L x y = d := by
  classical
  obtain ⟨P,e⟩ := profiles o.1 (.inl rfl) r
  obtain ⟨_,w,_,v,_,t⟩ := P.test {x}
  have n : ¬ Red (M.L w x) := by
    intro p
    exact P.disjoint o (e.symm ▸ r) ((t x (by simp)).2 ▸ reverseRed M p)
  obtain ⟨y,u,_,l⟩ := S.outs v o.1 n r
  exact ⟨y,⟨u,x,o.1,reverseRed M (l.symm ▸ r)⟩,l⟩

theorem Ordinary.red (h : S.Ordinary d x) : Red d := by
  obtain ⟨_,_,P,e,_⟩ := h
  exact e ▸ P.first.red

theorem Ordinary.all (h : S.Ordinary d x) (P : S.Pair b) (e : P.d = d) : Red (P.f x) := by
  have r := h.red
  obtain ⟨o,_,Q,m,p⟩ := h
  refine (P.cover o.1).resolve_right fun g ↦ ?_
  have j := P.joint Q (m.trans e.symm) g (p.symm ▸ r)
  have n := P.opposite x
  unfold Red at r
  omega

theorem Ordinary.omit (h : S.Ordinary d x) (v : S.Active y) (l : M.L x y = d)
    (P : S.Pair b) (e : P.d = d) : ¬ Red (P.f y) := by
  intro p
  have r := h.red
  have fy := (P.first.triangle r l (h.all P e) p).2
  have j : S.Ordinary d y := ⟨v,b,P,e,fy⟩
  obtain ⟨_,_,Q,u,m⟩ := h
  have n := (Q.first.triangle r l (m.symm ▸ r) (j.all Q u)).1
  unfold Red at r
  omega

theorem Ordinary.turn (h : S.Ordinary d x) (v : S.Active y) (l : M.L x y = d) :
    S.Ordinary (3-d) y := by
  have r := h.red
  obtain ⟨P,p⟩ := profiles v.1 (.inl rfl) (rr r)
  have n : P.d ≠ d := fun e ↦ h.omit v l P e (p.symm ▸ rr r)
  have s := P.first.red
  exact ⟨v,_,P,by unfold Red at r s; omega,p⟩

theorem Ordinary.other (h : S.Ordinary d x) (P : S.Pair b) (n : P.d ≠ d) :
    ¬ Red (P.f x) := by
  have r := h.red
  obtain ⟨y,v,l⟩ := h.1.full r
  have t := h.turn v l
  have s := P.first.red
  exact t.omit h.1 (rev r l) P (by unfold Red at r s; omega)

theorem Ordinary.unique (h : S.Ordinary d x) (p : S.Ordinary a x) : a = d := by
  have s := p.red
  obtain ⟨_,_,P,m,l⟩ := p
  by_contra n
  exact h.other P (m ▸ n) (l.symm ▸ s)

theorem Core.label (o : S.Core x) (P : S.Pair b) (f : Red (P.f x)) :
    P.f x = 3-P.d := by
  have n : P.f x ≠ P.d := fun e ↦ o.2 _ ⟨o.1,_,P,rfl,e⟩
  have s := P.first.red
  unfold Red at s f
  omega

theorem Core.contact (o : S.Core x) (k : Blue b) (r : Red d) :
    ∃ P : S.Pair b, P.d = d ∧ P.f x = 3-d := by
  obtain ⟨P,p⟩ := profiles o.1.1 k (rr r)
  have n := o.label P (p.symm ▸ rr r)
  have s := P.first.red
  exact ⟨P,by unfold Red at r s; omega,p⟩

theorem Core.omitted (o : S.Core x) (k : Blue b) (r : Red d) :
    ∃ P : S.Pair b, P.d = d ∧ ¬ Red (P.f x) := by
  obtain ⟨y,v,l⟩ := o.1.full r
  obtain ⟨P,p⟩ := profiles v.1 k (rr r)
  have m : P.d = d := by
    have s := P.first.red
    by_contra n
    have e : P.d = 3-d := by unfold Red at r s; omega
    have t := (Ordinary.turn (S := S) (x := y) (d := 3-d) ⟨v,b,P,e,p⟩ o.1 (rev r l))
    exact o.2 _ t
  refine ⟨P,m,fun f ↦ ?_⟩
  have q := (P.first.triangle r l f (p.symm ▸ rr r)).2
  unfold Red at r
  omega

theorem Core.side (o : S.Core x) (P : S.Pair b) (g : Red (P.g x)) : P.g x = P.d := by
  obtain ⟨Q,q,e⟩ := o.contact P.blue P.first.red
  exact (P.joint Q q g (e.symm ▸ rr P.first.red)).2

theorem Core.split (o : S.Core x) (v : S.Core y) (e : Red (M.L x y)) (P : S.Pair b) :
    Red (P.f x) ↔ ¬ Red (P.f y) := by
  constructor
  · intro p q
    have m := P.first.triangle e rfl p q
    have n := o.label P p
    have t := v.label P q
    unfold Red at e
    omega
  · intro q
    have u := (P.cover v.1.1).resolve_left q
    refine (P.cover o.1.1).resolve_right fun h ↦ ?_
    have m := P.second.triangle e rfl h u
    have n := o.side P h
    have t := v.side P u
    unfold Red at e
    omega

theorem Core.next (o : S.Core x) (r : Red d) :
    ∃ y, S.Core y ∧ M.L x y = d := by
  obtain ⟨P,m,p⟩ := o.omitted (.inl rfl) (rr r)
  obtain ⟨y,v,l,f⟩ := P.predecessor o.1 ((P.cover o.1.1).resolve_left p)
  have ry := P.first.red
  have u : S.Active y := ⟨v,x,o.1.1,l.symm ▸ ry⟩
  refine ⟨y,⟨u,fun a h ↦ ?_⟩,by rw [rev ry l,m,rd r]⟩
  by_cases t : P.d = a
  · exact o.2 _ (h.turn o.1 (l.trans t))
  · exact h.other P t f

theorem roleProfile (o : S.Active x) (k : Blue b) (r : Red d) :
    ∃ P : S.Pair b, P.d = d := by
  by_contra! no
  have all {y} (u : S.Active y) : S.Ordinary (3-d) y := by
    obtain ⟨P,p⟩ := profiles u.1 k (rr r)
    have n := no P
    have s := P.first.red
    exact ⟨u,_,P,by unfold Red at r s; omega,p⟩
  obtain ⟨y,v,l⟩ := o.full (rr r)
  have e := (all v).unique ((all o).turn v l)
  unfold Red at r
  omega

/-- The second column cannot have a successor at a core point of its support. -/
theorem Pair.two {t} (P : S.Pair b) (u : S.Has t P.d) (n : P.Free t)
    (o : S.Active x) (tx : M.L x t = P.d) (g : Red (P.g x))
    (no : ∀ y, S.Active y → M.L x y = P.d → ¬ Red (P.g y)) :
    ∃ y, ¬ S.A y ∧ S.i y = S.i x ∧ M.L t y = b := by
  have r := u.red
  have act {y} (v : ¬ S.A y) (l : Red (M.L x y)) : S.Active y :=
    ⟨v,x,o.1,reverseRed M l⟩
  by_contra! bad
  have h : S.High b t (S.i x) := by
    intro z v e p
    have zt := mt (M.eq_zero_iff t z).mp (show t ≠ z from fun c ↦ v (c ▸ u.1))
    have l : M.L t z < 5 := M.lt _ _
    have k := P.blue
    have m := bad z v e
    have j : M.L t z = 7-b := by unfold Red Blue at *; omega
    rw [flip M (br k) j,bd k]
  obtain ⟨y,w,e⟩ := P.point o g r
  have ry : Red (M.L x y) := e.symm ▸ r
  have a := act w ry
  have q := P.support n h a (S.same w o.1 (reverseRed M ry))
    ((P.cover w).resolve_right (no y a e))
  exact (comparable M r tx e q)

end RACatalog.S0N2.RA79.Deletion.Sum
