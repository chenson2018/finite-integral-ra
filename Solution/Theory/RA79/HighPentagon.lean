/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HighTests

/-!
# Red contacts and pentagons at a blue end

For a missed ordered comparison there is a joint red neighbour with a
red comparison back to the missed probe. Thus in the absence of three
pairwise contacts every contact gives red in both orders, and the graph
has diameter at most two. The ordinary obstruction to a two-colouring
then gives an induced pentagon.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndColumn.HighGraph
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal UnsignedEnd
variable {X : Type*} {M : code.Rep X} {b : ℕ}

abbrev Node (M : code.Rep X) (b : ℕ) := { P : Probe M // Far P b }

variable {P Q R : Node M b}

def Hit (P Q : Node M b) := Red (P.val.L Q.val)

/-- Either order of sampling, or the coupling given by a shared index. -/
def Touch (P Q : Node M b) :=
  Hit P Q ∨ Hit Q P ∨ ∀ᶠ i in U X, Red (M.L (P.val.val i) (Q.val.val i))

theorem Touch.symm (h : Touch P Q) : Touch Q P := by
  rcases h with e|e|e
  · exact .inr (.inl e)
  · exact .inl e
  exact .inr (.inr (e.mono fun _ t ↦ reverseRed M t))

theorem Hit.touch (h : Hit P Q) : Touch P Q := .inl h

private theorem onTail (k : Blue b) {x : X} {d : ℕ} (r : Red d)
    (t : CoversTail Q.val x d b) (F : Finset X) :
    ∃ y, Extreme M F b y ∧ Red (M.L x y) ∧ Q.val.support y := by
  obtain ⟨K,l,e⟩ := extremeProbe (M := M) k r x
  have good := (tests Q.val).hit.mp ((coversTail_iff k r).mp t K l e)
  obtain ⟨i,f,s,u⟩ := ((l F).and ((read K x).and good)).exists
  exact ⟨_,f,(s.trans e).symm ▸ r,u⟩

/-- One step of the path can always be made an ordered hit. -/
theorem bridge (k : Blue b) (no : ¬ Hit P Q) :
    ∃ R, Touch P R ∧ Hit R Q := by
  classical
  have : Nonempty X := ⟨P.val.val ∅⟩
  by_cases sub : Q.val.support ≤ P.val.support
  · obtain ⟨K,f,h⟩ := incoming k Q.property
    exact ⟨⟨K,f⟩,.inr (.inl ((tests P.val).hit.mpr
      (((tests Q.val).hit.mp h).mono fun _ t ↦ sub _ t))),h⟩
  obtain ⟨p,hp,mp⟩ : ∃ x, Q.val.support x ∧ ¬ P.val.support x := by
    by_contra! bad
    exact sub fun x ↦ bad x
  have good : ∀ᶠ i in U X, ∃ y, Extreme M i b y ∧ Red (M.L (P.val.val i) y) ∧
      Q.val.support y := by
    apply ((P.property {p}).and ((neg mp).and ((tests Q.val).observes P.val))).mono
    rintro i ⟨f,m,h⟩
    have t := tailAbove k Q.property hp ((f p (by simp)).resolve_left m) (fun a ↦ no (h.mp a))
    exact t.elim (fun a ↦ onTail (Q := Q) k (.inl rfl) a i)
      (fun a ↦ onTail (Q := Q) k (.inr rfl) a i)
  let y (i) := if h : ∃ y, Extreme M i b y ∧ Red (M.L (P.val.val i) y) ∧ Q.val.support y
    then h.choose else p
  have s : ∀ᶠ i in U X, Extreme M i b (y i) ∧ Red (M.L (P.val.val i) (y i)) ∧
      Q.val.support (y i) := good.mono fun i h ↦ by
    simp only [y,dite_eq_left h]
    exact h.choose_spec
  let K : Probe M := ⟨y⟩
  have f : Far K b := fun E ↦ ((large E).and s).mono fun _ e x m ↦ e.2.1 x (e.1 m)
  exact ⟨⟨K,f⟩,.inr (.inr (s.mono fun _ e ↦ e.2.1)),
    (tests Q.val).hit.mpr (s.mono fun _ e ↦ e.2.2)⟩


def Three (M : code.Rep X) (b : ℕ) :=
  ∃ P Q R : Node M b, Touch P Q ∧ Touch Q R ∧ Touch R P

theorem ordered (k : Blue b) (no : ¬ Three M b) (e : Touch P Q) : Hit P Q := by
  by_contra bad
  obtain ⟨R,a,c⟩ := bridge k bad
  exact no ⟨P,R,Q,a,c.touch,e.symm⟩

private theorem sidePair [Nonempty X] (k : Blue b) (R : Node M b) :
    ∃ P Q : Node M b, Touch P Q ∧ (Hit P R ↔ Hit Q R) := by
  classical
  let c (x : X) := decide (R.val.support x)
  have bad (F : Finset X) : ∃ x y, Extreme M F b x ∧ Extreme M F b y ∧
      Red (M.L x y) ∧ c x = c y := by
    by_contra! good
    exact notBipartite (M := M) k c ⟨F,good⟩
  choose x y z using bad
  let P : Node M b := ⟨⟨x⟩,fun F ↦ (large F).mono fun i sub a m ↦ (z i).1 a (sub m)⟩
  let Q : Node M b := ⟨⟨y⟩,fun F ↦ (large F).mono fun i sub a m ↦ (z i).2.1 a (sub m)⟩
  refine ⟨P,Q,.inr (.inr (Eventually.of_forall fun i ↦ (z i).2.2.1)),?_⟩
  obtain ⟨i,h,g⟩ := (((tests R.val).observes P.val).and
    ((tests R.val).observes Q.val)).exists
  have e := (z i).2.2.2
  simp only [c,decide_eq_decide] at e
  exact h.symm.trans (e.trans g)

def Both (P Q : Node M b) := Hit P Q ∧ Hit Q P

def Gap (P Q : Node M b) := P.val.L Q.val = b ∧ Q.val.L P.val = b

/-- A five-cycle with no red chord in either order of sampling. -/
def Five (M : code.Rep X) (b : ℕ) :=
  ∃ A B C D E : Node M b, Both A B ∧ Both B C ∧ Both C D ∧ Both D E ∧ Both E A ∧
    Gap A C ∧ Gap B D ∧ Gap C E ∧ Gap D A ∧ Gap E B

private theorem chord (no : ¬ Three M b) (a : Touch P Q) (d : Touch Q R) : Gap P R := by
  exact ⟨(values R.property P.val).resolve_left (fun u ↦ no ⟨_,_,_,a,d,.inr (.inl u)⟩),
    (values P.property R.val).resolve_left (fun u ↦ no ⟨_,_,_,a,d,.inl u⟩)⟩

/-- Either three pairs have red contacts, or there is a chordless
five-cycle with red comparisons in both orders along every edge. -/
theorem threeOrFive [Nonempty X] (k : Blue b) : Three M b ∨ Five M b := by
  classical
  refine or_iff_not_imp_left.mpr fun no ↦ ?_
  obtain ⟨K,f,_⟩ := extremeProbe (M := M) k (.inl rfl) (Classical.arbitrary X)
  let A : Node M b := ⟨K,f⟩
  obtain ⟨C,D,cd,e⟩ := sidePair k A
  have miss : ¬ Hit C A := fun v ↦ no ⟨_,_,_,cd,(e.mp v).touch,v.touch.symm⟩
  obtain ⟨B,cb,ba⟩ := bridge k miss
  obtain ⟨E,de,ea⟩ := bridge k (mt e.mpr miss)
  have pair {U V : Node M b} (h : Touch U V) : Both U V :=
    ⟨ordered k no h,ordered k no h.symm⟩
  exact ⟨A,B,C,D,E,pair ba.touch.symm,pair cb.symm,pair cd,pair de,pair ea.touch,
    chord no ba.touch.symm cb.symm,chord no cb.symm cd,chord no cd de,
    chord no de ea.touch,chord no ea.touch ba.touch.symm⟩

end RACatalog.S0N2.RA79.EndColumn.HighGraph
