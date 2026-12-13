/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.SeparatorIteration

/-!
# Recovering the original parts from splitters in 79₈₃

A splitter of a separator family is blue to both other families.
Comparisons with the original order can rule out either of the two
outer profiles. When they rule out both, maximality puts the new
splitter in the original part.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

variable {X : Type*} {M : code.Rep X} {A B C P Q R : X → Prop}

/-- No vertex can be adjoined to A while keeping B and C fixed. -/
def FullPart (M : code.Rep X) (A B C : X → Prop) :=
  ∀ u, (∀ y, B y → Red (M.L u y)) → (∀ z, C z → Red (M.L u z)) → A u

namespace SeparatorStep

variable (s : SeparatorStep M A B C P Q R)
  {u p v t x y : X}

include s

/-- A blue path from u through t to x in A rules out a
member of Q below u, unless u and x are red to one another. -/
theorem upper {q} (ax : A x) (ut : M.L u t = 3)
    (tx : M.L t x = 3) (n : ¬ Red (M.L u x)) (hq : Q q) : M.L q u ≠ 3 :=
  fun qu ↦ n (diagonal M (.inl rfl) ut tx ((s.second _ hq).2.2 _ ax) qu)

theorem lower {r} (ax : A x) (xt : M.L x t = 3)
    (tu : M.L t u = 3) (n : ¬ Red (M.L u x)) (hr : R r) : M.L u r ≠ 3 :=
  fun ur ↦ n (diagonal M (.inl rfl) ur ((s.third _ hr).2.1 _ ax) xt tu)

/-- Each endpoint of a two-step red path supplies a way to certify
a blue comparison. The two tests are independent. -/
theorem recover {l h : X} (hp : P p) (hv : P v)
    (pu : M.L p u = 1) (uv : M.L u v = 1)
    (ax : A x) (hl : P l) (xl : M.L x l = 3) (lu : M.L l u = 3) (xv : M.L x v = 1)
    (ay : A y) (hh : P h) (uh : M.L u h = 3) (hy : M.L h y = 3) (py' : M.L p y = 1) :
    InternalSeparator M P Q R u := by
  have up {q} (hq : Q q) := s.upper ay uh hy (comparable M (.inl rfl) pu py') hq
  have down {r} (hr : R r) := s.lower ax xl lu (sameRed M (.inl uv) (uv.trans xv.symm)) hr
  obtain ⟨_,q,r,_,hq,hr⟩ := s.inhabited
  obtain ⟨d,rd,cyc⟩ := s.red.cycle hp hq hr
  have clear {w} (red : Red (M.L p w)) (e : M.L p w = M.L v w) :
      M.L u w = 3 ∨ M.L u w = 4 := by
    have n : ¬ Red (M.L u w) := by
      intro uw
      have a := (redTriangle M pu red uw).1
      have b := (redTriangle M uv uw (e ▸ red)).2
      rw [M.L_conv sound.lawful u w,a] at b
      contradiction
    have nz : M.L u w ≠ 0 := by
      intro z
      obtain rfl := (M.eq_zero_iff _ _).mp z
      rw [pu,M.L_conv sound.lawful u v,uv] at e
      contradiction
    have : M.L u w < 5 := M.lt _ _
    unfold Red at n
    omega
  refine ⟨⟨l,h,hl,hh,lu,uh⟩,.inl ⟨?_,?_⟩⟩
  · intro w hw
    exact (clear (s.red.ab _ _ hp hw) ((cyc.1 _ _ hp hw).trans
      (cyc.1 _ _ hv hw).symm)).resolve_right (fun e ↦ up hw (flip M (.inr rfl) e))
  intro w hw
  have e := (cyc.2.2 _ _ hw hp).trans (cyc.2.2 _ _ hw hv).symm
  have a : M.L p w = M.L v w := by
    rw [M.L_conv sound.lawful w p,M.L_conv sound.lawful w v,e]
  exact flip M (.inr rfl) ((clear (s.red.ca.symm _ _ hp hw) a).resolve_left (down hw))

/-- Split two intervals whose right and left endpoints overlap.
If the new vertex sees splitters inside the overlap on both sides,
it can be adjoined to the original part. -/
theorem overlap {I : Type*} [LinearOrder I] {a : I → X} {f : I → I → X} {d}
    (o : OrderedSplitters M a f 3 d 4) (orig : ∀ i, A (a i))
    {i j k m} (ij : i < j) (km : k < m) (hp : P (f i j)) (hv : P (f k m))
    (pu : M.L (f i j) u = 1) (uv : M.L u (f k m) = 1)
    (inside : InsidePart M (fun t ↦ P t ∧ ∃ b c, k < b ∧ b < c ∧ c < j ∧ t = f b c) u) :
    InternalSeparator M P Q R u := by
  obtain ⟨_,_,⟨hl,b,c,kb,bc,_,rfl⟩,⟨hh,e,g,_,eg,gj,rfl⟩,lu,uh⟩ := inside
  exact s.recover hp hv pu uv (orig k) hl (o.labels _ _ _ kb bc).1 lu (o.path _ _ km).1
    (orig j) hh uh (flip M (.inr rfl) (o.labels _ _ _ eg gj).2.2) (o.path _ _ ij).2

theorem member (full : FullPart M A B C) (i : InternalSeparator M P Q R u) : A u :=
  full _ (fun _ b ↦ s.enlarge.ab _ _ (.inr i) (.inl b))
    fun _ c ↦ s.enlarge.ca.symm _ _ (.inr i) (.inl c)

/-- Unlike arbitrary maximal enlargement, adjoining just the separators
keeps all three families P,Q,R valid for the enlarged original parts. -/
theorem stable : SeparatorStep M (fun x ↦ A x ∨ InternalSeparator M P Q R x)
    (fun y ↦ B y ∨ InternalSeparator M Q R P y)
    (fun z ↦ C z ∨ InternalSeparator M R P Q z) P Q R := by
  have one {D E F U V W : X → Prop} (h : SeparatorStep M D E F U V W) (p) (hp : U p) :
      InsidePart M (fun x ↦ D x ∨ InternalSeparator M U V W x) p ∧
      SeparatesParts M (fun y ↦ E y ∨ InternalSeparator M V W U y)
        (fun z ↦ F z ∨ InternalSeparator M W U V z) p := by
    obtain ⟨⟨x,y,a,b,xp,py⟩,first,last⟩ := h.first p hp
    exact ⟨⟨x,y,.inl a,.inl b,xp,py⟩,fun _ e ↦ e.elim (first _)
      (fun j ↦ (h.rotate.aligned _ j).2 _ hp),fun _ e ↦ e.elim (last _)
      (fun j ↦ (h.rotate.rotate.aligned _ j).1 _ hp)⟩
  exact ⟨s.enlarge,s.inhabited,one s,one s.rotate,one s.rotate.rotate⟩

end SeparatorStep

/-- Three successive enlargements suffice to make all three parts full.
Each previously enlarged part stays full as the other parts grow. -/
theorem RedParts.fullExtension (r : RedParts M A B C) :
    ∃ A' B' C' : X → Prop, (∀ x, A x → A' x) ∧ (∀ x, B x → B' x) ∧ (∀ x, C x → C' x) ∧
      RedParts M A' B' C' ∧ FullPart M A' B' C' ∧ FullPart M B' C' A' ∧ FullPart M C' A' B' := by
  let add (U V : X → Prop) (x : X) :=
    (∀ y, U y → Red (M.L x y)) ∧ (∀ z, V z → Red (M.L x z))
  let A' := add B C
  let B' := add C A'
  let C' := add A' B'
  have a : ∀ x, A x → A' x := fun _ h ↦ ⟨fun _ k ↦ r.ab _ _ h k,fun _ k ↦ r.ca.symm _ _ h k⟩
  have b : ∀ y, B y → B' y := fun _ h ↦
    ⟨fun _ k ↦ r.bc _ _ h k,fun _ k ↦ reverseRed M (k.1 _ h)⟩
  have c : ∀ z, C z → C' z := fun _ h ↦
    ⟨fun _ k ↦ reverseRed M (k.2 _ h),fun _ k ↦ reverseRed M (k.1 _ h)⟩
  exact ⟨A',B',C',a,b,c,⟨fun _ _ h k ↦ reverseRed M (k.2 _ h),
    fun _ _ h k ↦ reverseRed M (k.2 _ h),fun _ _ h k ↦ h.1 _ k⟩,
    fun _ h k ↦ ⟨fun _ t ↦ h _ (b _ t),fun _ t ↦ k _ (c _ t)⟩,
    fun _ h k ↦ ⟨fun _ t ↦ h _ (c _ t),k⟩,fun _ h k ↦ ⟨h,k⟩⟩

end RACatalog.S0N2.RA79
