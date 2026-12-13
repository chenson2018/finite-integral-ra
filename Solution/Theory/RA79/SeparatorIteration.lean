/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.SeparatorFamilies

/-!
# Iterating cyclic separations in 79₈₃

Suppose P, Q, R are nonempty families of internal separators of
A, B, C, numbered so that C < P < B, A < Q < C and B < R < A.
Even one point of Q below a point u and one point of R above u
prevent u being internal to P. Hence all second-round separators
continue in the original direction. They can be adjoined to the
three original parts simultaneously, preserving every cross arrow.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

variable {X : Type*} (M : code.Rep X)

/-- One step, allowing arbitrary nonempty subfamilies of the separators. -/
structure SeparatorStep (A B C P Q R : X → Prop) : Prop where
  base : RedParts M A B C
  inhabited : ∃ p q r, P p ∧ Q q ∧ R r
  first : ∀ p, P p → InsidePart M A p ∧ SeparatesParts M B C p
  second : ∀ q, Q q → InsidePart M B q ∧ SeparatesParts M C A q
  third : ∀ r, R r → InsidePart M C r ∧ SeparatesParts M A B r

namespace SeparatorStep

variable {M} {A B C P Q R : X → Prop} (s : SeparatorStep M A B C P Q R)

include s

theorem rotate : SeparatorStep M B C A Q R P := by
  obtain ⟨p,q,r,h,i,j⟩ := s.inhabited
  exact ⟨s.base.rotate,⟨q,r,p,i,j,h⟩,s.second,s.third,s.first⟩

theorem red : RedParts M P Q R := by
  obtain ⟨p,q,r,h,i,j⟩ := s.inhabited
  have a (x) (u : P x) : InternalSeparator M A B C x :=
    ⟨(s.first _ u).1,.inl (s.first _ u).2⟩
  have b (y) (v : Q y) : InternalSeparator M B C A y :=
    ⟨(s.second _ v).1,.inl (s.second _ v).2⟩
  have c (z) (w : R z) : InternalSeparator M C A B z :=
    ⟨(s.third _ w).1,.inl (s.third _ w).2⟩
  have t := s.base.separatorParts (a _ h) (b _ i) (c _ j)
  exact ⟨fun _ _ u v ↦ t.ab _ _ (a _ u) (b _ v),
    fun _ _ v w ↦ t.bc _ _ (b _ v) (c _ w),
    fun _ _ w u ↦ t.ca _ _ (c _ w) (a _ u)⟩

private theorem avoid {x y z u : X} (ax : A x) (by' : B y) (cz : C z)
    (a : Red (M.L u x)) (b : Red (M.L u y)) (c : Red (M.L u z)) : False := by
  have ab : M.L u x ≠ M.L u y := fun e ↦ comparable M a rfl e.symm (s.base.ab _ _ ax by')
  have bc : M.L u y ≠ M.L u z := fun e ↦ comparable M b rfl e.symm (s.base.bc _ _ by' cz)
  have ca : M.L u z ≠ M.L u x := fun e ↦ comparable M c rfl e.symm (s.base.ca _ _ cz ax)
  unfold Red at a b c
  omega

/-- A point between Q and R in the forbidden direction cannot also
lie between two members of P. Each of three blue squares would
force a red edge from the point to a different original part. -/
theorem noReverse {u q r : X} (i : InsidePart M P u) (hq : Q q) (hr : R r)
    (qu : M.L q u = 3) (ur : M.L u r = 3) : False := by
  obtain ⟨p,t,hp,ht,pu,ut⟩ := i
  obtain ⟨x,_,ax,_⟩ := (s.first _ hp).1
  obtain ⟨y,_,by',_,yq,_⟩ := (s.second _ hq).1
  obtain ⟨_,z,_,cz,_,rz⟩ := (s.third _ hr).1
  have a := diagonal M (.inl rfl) ur ((s.third _ hr).2.1 _ ax)
    ((s.second _ hq).2.2 _ ax) qu
  have b := diagonal M (.inl rfl) ut ((s.first _ ht).2.1 _ by') yq qu
  have c := diagonal M (.inl rfl) ur rz ((s.first _ hp).2.2 _ cz) pu
  exact s.avoid ax by' cz a b c

/-- Even two blue directions to Q alone are impossible. -/
theorem noThroughSecond {u q v : X} (i : InsidePart M P u) (hq : Q q) (hv : Q v)
    (qu : M.L q u = 3) (uv : M.L u v = 3) : False := by
  obtain ⟨p,t,hp,ht,pu,ut⟩ := i
  obtain ⟨_,x,_,ax,_,tx⟩ := (s.first _ ht).1
  obtain ⟨y,_,by',_,yq,_⟩ := (s.second _ hq).1
  obtain ⟨_,_,r,_,_,hr⟩ := s.inhabited
  obtain ⟨z,_,cz,_⟩ := (s.third _ hr).1
  have a := diagonal M (.inl rfl) ut tx ((s.second _ hq).2.2 _ ax) qu
  have b := diagonal M (.inl rfl) ut ((s.first _ ht).2.1 _ by') yq qu
  have c := diagonal M (.inl rfl) uv ((s.second _ hv).2.1 _ cz)
    ((s.first _ hp).2.2 _ cz) pu
  exact s.avoid ax by' cz a b c

theorem noThroughThird {u v r : X} (i : InsidePart M P u) (hv : R v) (hr : R r)
    (vu : M.L v u = 3) (ur : M.L u r = 3) : False := by
  obtain ⟨p,t,hp,ht,pu,ut⟩ := i
  obtain ⟨x,_,ax,_,xp,_⟩ := (s.first _ hp).1
  obtain ⟨_,q,_,_,hq,_⟩ := s.inhabited
  obtain ⟨y,_,by',_⟩ := (s.second _ hq).1
  obtain ⟨_,z,_,cz,_,rz⟩ := (s.third _ hr).1
  have a := diagonal M (.inl rfl) ur ((s.third _ hr).2.1 _ ax) xp pu
  have b := diagonal M (.inl rfl) ut ((s.first _ ht).2.1 _ by')
    ((s.third _ hv).2.2 _ by') vu
  have c := diagonal M (.inl rfl) ur rz ((s.first _ hp).2.2 _ cz) pu
  exact s.avoid ax by' cz a b c

/-- A point internal to P with blue comparisons to Q and R is
below both, above both, or between them with the prescribed orientation. -/
theorem trichotomy {u : X} (i : InsidePart M P u)
    (b : ∀ v, Q v ∨ R v → M.L u v = 3 ∨ M.L u v = 4) :
    (∀ v, Q v ∨ R v → M.L u v = 3) ∨ (∀ v, Q v ∨ R v → M.L v u = 3) ∨
      SeparatesParts M Q R u := by
  by_cases low : ∀ v, R v → M.L v u = 3
  · by_cases high : ∀ v, Q v → M.L u v = 3
    · exact .inr (.inr ⟨high,low⟩)
    push Not at high
    obtain ⟨q,hq,n⟩ := high
    have qu := flip M (.inr rfl) ((b q (.inl hq)).resolve_left n)
    right
    left
    rintro v (hv|hv)
    · exact flip M (.inr rfl) ((b v (.inl hv)).resolve_left (s.noThroughSecond i hq hv qu))
    exact low v hv
  push Not at low
  obtain ⟨r,hr,n⟩ := low
  have ur := (b r (.inr hr)).resolve_right (fun e ↦ n (flip M (.inr rfl) e))
  left
  intro v hv
  apply (b v hv).resolve_right
  intro e
  have vu := flip M (.inr rfl) e
  rcases hv with h|h
  · exact s.noReverse i h hr vu ur
  exact s.noThroughThird i h hr vu ur

/-- No assumptions on the presence of the other two new families. -/
theorem aligned : AlignedParts M P Q R := by
  rintro u ⟨i,h|h⟩
  · exact h
  obtain ⟨_,q,r,_,hq,hr⟩ := s.inhabited
  exact (s.noReverse i hq hr (h.2 _ hq) (h.1 _ hr)).elim

/-- A second-round ordered splitter with both blue signs in its
three slots has just three possible profiles on the other parts. -/
theorem ordered {I : Type*} [LinearOrder I] {x : I → X} {t : I → I → X}
    {a b c : ℕ} (o : OrderedSplitters M x t a b c) (part : P = (· ∈ Set.range x))
    {i j k l m} (ik : i < k) (kl : k < l) (lm : l < m) (mj : m < j)
    (left : a = 3 ∨ b = 3 ∨ c = 3) (right : a = 4 ∨ b = 4 ∨ c = 4) :
    (∀ v, Q v ∨ R v → M.L (t k m) v = 3) ∨
    (∀ v, Q v ∨ R v → M.L v (t k m) = 3) ∨ SeparatesParts M Q R (t k m) := by
  subst P
  apply s.trichotomy (o.inside ik kl lm mj left right)
  obtain ⟨p,q,r,hp,hq,hr⟩ := s.inhabited
  obtain ⟨d,rd,cyc⟩ := s.red.cycle hp hq hr
  rintro v (hv|hv)
  · exact o.clear (kl.trans lm) rd (fun n ↦ cyc.1 _ _ ⟨n,rfl⟩ hv)
  have rv : Red (code.conv d) := by
    rcases rd with rfl|rfl
    · exact .inr rfl
    exact .inl rfl
  apply o.clear (kl.trans lm) rv
  intro n
  rw [M.L_conv sound.lawful v (x n),cyc.2.2 _ _ hv ⟨n,rfl⟩]

private theorem cross : CrossRed M (fun x ↦ A x ∨ InternalSeparator M P Q R x)
    (fun y ↦ B y ∨ InternalSeparator M Q R P y) := by
  obtain ⟨_,_,r,_,_,hr⟩ := s.inhabited
  rintro x y (a|a) (b|b)
  · exact s.base.ab _ _ a b
  · obtain ⟨q,_,hq,_,qy,_⟩ := b.1
    exact diagonal M (.inl rfl) ((s.second _ hq).2.2 _ a) qy
      ((s.rotate.aligned _ b).1 _ hr) ((s.third _ hr).2.1 _ a)
  · obtain ⟨_,t,_,ht,_,xt⟩ := a.1
    exact diagonal M (.inl rfl) xt ((s.first _ ht).2.1 _ b)
      ((s.third _ hr).2.2 _ b) ((s.aligned _ a).2 _ hr)
  obtain ⟨_,p,_,hp,_,xp⟩ := a.1
  exact diagonal M (.inl rfl) xp ((s.rotate.aligned _ b).2 _ hp)
    ((s.rotate.aligned _ b).1 _ hr) ((s.aligned _ a).2 _ hr)

/-- Adjoining all the second-round separators preserves the tripartition. -/
theorem enlarge : RedParts M (fun x ↦ A x ∨ InternalSeparator M P Q R x)
    (fun y ↦ B y ∨ InternalSeparator M Q R P y)
    (fun z ↦ C z ∨ InternalSeparator M R P Q z) :=
  ⟨s.cross,s.rotate.cross,s.rotate.rotate.cross⟩

end SeparatorStep

end RACatalog.S0N2.RA79
