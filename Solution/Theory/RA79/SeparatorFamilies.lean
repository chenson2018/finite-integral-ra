/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.OrderedSplitters

/-!
# Comparing the three families of splitters in 79₈₃

Suppose that a vertex has blue comparisons in both directions with its
own part, and separates the two other parts completely in blue. If such
vertices exist at all three parts, every choice induces the same cyclic
order of separations. The three entire families themselves form another
complete tripartite graph, with one direction of red arrows throughout.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

variable {X : Type*} (M : code.Rep X) {A B C : X → Prop}

/-- The part A has a point on either side of u. -/
def InsidePart (A : X → Prop) (u : X) :=
  ∃ x y, A x ∧ A y ∧ M.L x u = 3 ∧ M.L u y = 3

/-- All of C precedes u, and u precedes all of B. -/
def SeparatesParts (B C : X → Prop) (u : X) :=
  (∀ y, B y → M.L u y = 3) ∧ ∀ z, C z → M.L z u = 3

def InternalSeparator (A B C : X → Prop) (u : X) :=
  InsidePart M A u ∧ (SeparatesParts M B C u ∨ SeparatesParts M C B u)

/-- Every vertex of one part sees every vertex of the next in red. -/
def CrossRed (A B : X → Prop) := ∀ x y, A x → B y → Red (M.L x y)

structure RedParts (A B C : X → Prop) : Prop where
  ab : CrossRed M A B
  bc : CrossRed M B C
  ca : CrossRed M C A

/-- A single red direction for all three cross relations. -/
def PartCycle (A B C : X → Prop) (d : ℕ) :=
  (∀ x y, A x → B y → M.L x y = d) ∧
  (∀ y z, B y → C z → M.L y z = d) ∧
  (∀ z x, C z → A x → M.L z x = d)

variable {M}

theorem CrossRed.symm (h : CrossRed M A B) : CrossRed M B A :=
  fun _ _ b a ↦ reverseRed M (h _ _ a b)

theorem RedParts.rotate (h : RedParts M A B C) : RedParts M B C A :=
  ⟨h.bc,h.ca,h.ab⟩

private theorem rotateLabel {x y z} (xy : Red (M.L x y)) (yz : Red (M.L y z))
    (zx : Red (M.L z x)) : M.L y z = M.L x y ∧ M.L z x = M.L x y := by
  rcases xy with e|e
  · rw [e]
    exact redTriangle M e (reverseRed M zx) yz
  have yx : M.L y x = 1 := by rw [M.L_conv sound.lawful x y,e]; rfl
  obtain ⟨xz,zy⟩ := redTriangle M yx yz (reverseRed M zx)
  rw [M.L_conv sound.lawful z y,M.L_conv sound.lawful x z,zy,xz,e]
  exact ⟨rfl,rfl⟩

theorem RedParts.cycle (h : RedParts M A B C) {x y z} (a : A x) (b : B y) (c : C z) :
    ∃ d, Red d ∧ PartCycle M A B C d := by
  let d := M.L x y
  have e {i j k} (u : A i) (v : B j) (w : C k) :=
    rotateLabel (h.ab _ _ u v) (h.bc _ _ v w) (h.ca _ _ w u)
  have bc (j k) (v : B j) (w : C k) : M.L j k = d :=
    (e a v w).1.trans ((e a v c).2.symm.trans (e a b c).2)
  refine ⟨d,h.ab _ _ a b,fun i j u v ↦ (e u v c).1.symm.trans (bc _ _ v c),bc,?_⟩
  exact fun k i w u ↦ (e u b w).2.trans ((e u b w).1.symm.trans (bc _ _ b w))

theorem PartCycle.independent {d : ℕ} (h : PartCycle M A B C d) (rd : Red d)
    {x y z} (a : A x) (b : B y) (c : C z) :
    Independent M A ∧ Independent M B ∧ Independent M C :=
  ⟨fun _ _ u v ↦ comparable M rd (h.2.2 _ _ c u) (h.2.2 _ _ c v),
   fun _ _ u v ↦ comparable M rd (h.1 _ _ a u) (h.1 _ _ a v),
   fun _ _ u v ↦ comparable M rd (h.2.1 _ _ b u) (h.2.1 _ _ b v)⟩

namespace InternalSeparator

variable {u v w : X}

/-- A red triangle cannot lie in the common blue interval of two
red-adjacent vertices. A reverse midpoint would see it all in red. -/
theorem noTriangleBetween {x y : X} (xy : Red (M.L x y))
    (uv : Red (M.L u v)) (vw : Red (M.L v w)) (wu : Red (M.L w u))
    (xu : M.L x u = 3) (uy : M.L u y = 3) (xv : M.L x v = 3) (vy : M.L v y = 3)
    (xw : M.L x w = 3) (wy : M.L w y = 3) : False := by
  obtain ⟨t,yt,tx⟩ := middle M (.inl rfl) (reverseRed M xy)
  have tu := diagonal M (.inl rfl) tx xu uy yt
  have tv := diagonal M (.inl rfl) tx xv vy yt
  have tw := diagonal M (.inl rfl) tx xw wy yt
  have a : M.L t u ≠ M.L t v := fun e ↦ comparable M tu rfl e.symm uv
  have b : M.L t v ≠ M.L t w := fun e ↦ comparable M tv rfl e.symm vw
  have c : M.L t w ≠ M.L t u := fun e ↦ comparable M tw rfl e.symm wu
  unfold Red at tu tv tw
  omega

/-- Opposite blue paths between u and v force a red edge. -/
private theorem aligned (iu : InsidePart M A u) (su : SeparatesParts M B C u)
    (sv : SeparatesParts M C A v) {z} (cz : C z) : Red (M.L u v) := by
  obtain ⟨_,x,_,ax,_,ux⟩ := iu
  exact diagonal M (.inl rfl) ux (sv.2 _ ax) (sv.1 _ cz) (su.2 _ cz)

/-- If the third separator points the other way, all three are red
to one another and lie between the same two red-adjacent points. -/
private theorem mixed (ab : CrossRed M A B)
    (iu : InsidePart M A u) (iv : InsidePart M B v) (iw : InsidePart M C w)
    (su : SeparatesParts M B C u) (sv : SeparatesParts M C A v)
    (sw : SeparatesParts M B A w) : False := by
  obtain ⟨x,x',ax,ax',xu,ux⟩ := iu
  obtain ⟨y',y,by'',by',yv,vy⟩ := iv
  obtain ⟨z,z',cz,cz',zw,wz⟩ := iw
  have uv := diagonal M (.inl rfl) ux (sv.2 _ ax') (sv.1 _ cz) (su.2 _ cz)
  have vw := diagonal M (.inl rfl) (sv.1 _ cz) zw (sw.1 _ by'') yv
  have wu := diagonal M (.inl rfl) wz (su.2 _ cz') ux (sw.2 _ ax')
  exact noTriangleBetween (ab _ _ ax by') uv vw wu xu (su.1 _ by')
    (sv.2 _ ax) vy (sw.2 _ ax) (sw.1 _ by')

/-- The cycle of blue separations has a common direction. -/
theorem coherent (r : RedParts M A B C)
    (a : InternalSeparator M A B C u) (b : InternalSeparator M B C A v)
    (c : InternalSeparator M C A B w) :
    (SeparatesParts M B C u ∧ SeparatesParts M C A v ∧ SeparatesParts M A B w) ∨
    (SeparatesParts M C B u ∧ SeparatesParts M A C v ∧ SeparatesParts M B A w) := by
  rcases a with ⟨i,a|a⟩ <;> rcases b with ⟨j,b|b⟩ <;> rcases c with ⟨k,c|c⟩
  · exact .inl ⟨a,b,c⟩
  · exact (mixed r.ab i j k a b c).elim
  · exact (mixed r.ca k i j c a b).elim
  · exact (mixed r.bc.symm k j i c b a).elim
  · exact (mixed r.bc j k i b c a).elim
  · exact (mixed r.ca.symm i k j a c b).elim
  · exact (mixed r.ab.symm j i k b a c).elim
  · exact .inr ⟨a,b,c⟩

theorem red (r : RedParts M A B C)
    (a : InternalSeparator M A B C u) (b : InternalSeparator M B C A v)
    (c : InternalSeparator M C A B w) : Red (M.L u v) := by
  obtain ⟨z,_,h,_⟩ := c.1
  rcases coherent r a b c with ⟨s,t,_⟩|⟨s,t,_⟩
  · exact aligned a.1 s t h
  exact reverseRed M (aligned b.1 t s h)

end InternalSeparator

/-- The direction is shared by the whole family, even for separators
that were not part of the chosen triple. -/
def AlignedParts (M : code.Rep X) (A B C : X → Prop) :=
  ∀ u, InternalSeparator M A B C u → SeparatesParts M B C u

namespace RedParts

variable {u v w : X} (r : RedParts M A B C)

include r

theorem separatorParts
    (a : InternalSeparator M A B C u) (b : InternalSeparator M B C A v)
    (c : InternalSeparator M C A B w) :
    RedParts M (InternalSeparator M A B C) (InternalSeparator M B C A)
      (InternalSeparator M C A B) :=
  ⟨fun _ _ i j ↦ InternalSeparator.red r i j c,
   fun _ _ i j ↦ InternalSeparator.red r.rotate i j a,
   fun _ _ i j ↦ InternalSeparator.red r.rotate.rotate i j b⟩

theorem separatorCycle
    (a : InternalSeparator M A B C u) (b : InternalSeparator M B C A v)
    (c : InternalSeparator M C A B w) :
    ∃ d, Red d ∧ PartCycle M (InternalSeparator M A B C)
      (InternalSeparator M B C A) (InternalSeparator M C A B) d ∧
      Independent M (InternalSeparator M A B C) ∧
      Independent M (InternalSeparator M B C A) ∧
      Independent M (InternalSeparator M C A B) := by
  obtain ⟨d,rd,cyc⟩ := (r.separatorParts a b c).cycle a b c
  exact ⟨d,rd,cyc,cyc.independent rd a b c⟩

private theorem allAligned
    (b : InternalSeparator M B C A v) (c : InternalSeparator M C A B w)
    (s : SeparatesParts M C A v) : AlignedParts M A B C := by
  intro x hx
  rcases InternalSeparator.coherent r hx b c with t|⟨_,t,_⟩
  · exact t.1
  obtain ⟨z,_,cz,_⟩ := c.1
  have := flip M (.inl rfl) (s.1 _ cz)
  have := t.2 _ cz
  omega

private theorem allReversed
    (b : InternalSeparator M B C A v) (c : InternalSeparator M C A B w)
    (s : SeparatesParts M A C v) : AlignedParts M A C B := by
  intro x hx
  have m : InternalSeparator M A B C x := ⟨hx.1,hx.2.symm⟩
  rcases InternalSeparator.coherent r m b c with ⟨_,t,_⟩|t
  · obtain ⟨z,_,cz,_⟩ := c.1
    have := flip M (.inl rfl) (t.1 _ cz)
    have := s.2 _ cz
    omega
  exact t.1

/-- When all three separator families are present, every one of
their members has the same sense of separation around the cycle. -/
theorem separatorDirection
    (a : InternalSeparator M A B C u) (b : InternalSeparator M B C A v)
    (c : InternalSeparator M C A B w) :
    (AlignedParts M A B C ∧ AlignedParts M B C A ∧ AlignedParts M C A B) ∨
    (AlignedParts M A C B ∧ AlignedParts M B A C ∧ AlignedParts M C B A) := by
  rcases InternalSeparator.coherent r a b c with ⟨i,j,k⟩|⟨i,j,k⟩
  · exact .inl ⟨r.allAligned b c j,r.rotate.allAligned c a k,
      r.rotate.rotate.allAligned a b i⟩
  exact .inr ⟨r.allReversed b c j,r.rotate.allReversed c a k,
    r.rotate.rotate.allReversed a b i⟩

end RedParts

/-- A splitter with a blue comparison in each direction on its own
order is internal. The two comparisons can come from any two of the
three slots. -/
theorem OrderedSplitters.inside {I : Type*} [LinearOrder I] {x : I → X} {t : I → I → X}
    {a b c : ℕ} (s : OrderedSplitters M x t a b c) {i j k l m}
    (ik : i < k) (kl : k < l) (lm : l < m) (mj : m < j)
    (left : a = 3 ∨ b = 3 ∨ c = 3) (right : a = 4 ∨ b = 4 ∨ c = 4) :
    InsidePart M (· ∈ Set.range x) (t k m) := by
  have km := kl.trans lm
  have p := (s.labels _ _ _ ik km).1
  have q := (s.labels _ _ _ kl lm).2.1
  have r := (s.labels _ _ _ km mj).2.2
  have slot (d) (h : a = d ∨ b = d ∨ c = d) : ∃ n, M.L (x n) (t k m) = d := by
    rcases h with h|h|h
    · exact ⟨i,p.trans h⟩
    · exact ⟨l,q.trans h⟩
    exact ⟨j,r.trans h⟩
  obtain ⟨u,ut⟩ := slot _ left
  obtain ⟨v,vt⟩ := slot _ right
  exact ⟨_,_,⟨u,rfl⟩,⟨v,rfl⟩,ut,flip M (.inr rfl) vt⟩

/-- A point below all three parts and one above all three cannot
be red to one another. One point in each part already suffices. -/
theorem RedParts.across {u v x y z} (r : RedParts M A B C) (a : A x) (b : B y) (c : C z)
    (ux : M.L u x = 3) (xv : M.L x v = 3)
    (uy : M.L u y = 3) (yv : M.L y v = 3)
    (uz : M.L u z = 3) (zv : M.L z v = 3) : M.L u v = 3 := by
  exact step M (.inl rfl) ux xv (fun e ↦ InternalSeparator.noTriangleBetween e
    (r.ab _ _ a b) (r.bc _ _ b c) (r.ca _ _ c a) ux xv uy yv uz zv)

end RACatalog.S0N2.RA79
