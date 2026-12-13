/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.TwelvePoints

/-!
# A six-point test for any finite list of extreme supports

For each support, two auxiliary blocks cover its complement. Pick two
blue-related points with identical memberships and missing signs in
all auxiliary blocks. Two paths sharing a point suffice to test all
supports missed by the first of the two points.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
variable {X : Type*} {M : code.Rep X} {x y : X} {b : ℕ}

/-- Each individual support at an end has complement covered by two blocks. -/
theorem outsideSupport (k : Blue b) (i : Index M b) :
    ∃ A B, Block M A ∧ Block M B ∧ ∀ x, i.val x ∨ A x ∨ B x := by
  let p := pick i
  choose l e lo using fun F ↦ extreme M (.inl rfl) (br k) (p.val F) F
  choose w a c using fun F ↦ middle M k (show Red (M.L (p.val F) (l F)) from .inl (e F))
  let q : Probe M := ⟨l⟩
  let t : Probe M := ⟨w⟩
  have m : Reciprocal.Return q p t b :=
    ⟨k,fun F ↦ (large F).mono fun j sub x h ↦ lo j x (sub h),far i,
      Eventually.of_forall fun j ↦ reverseRed M (.inl (e j)),
      Eventually.of_forall a,Eventually.of_forall c⟩
  obtain ⟨_,h⟩ := m.realize
  refine ⟨q.support,t.support,limitBlock M q.val (fun _ g ↦ g),
    limitBlock M t.val (fun _ g ↦ g),fun x ↦ ?_⟩
  rw [← picked i]
  rcases h.cover x with f|f|f
  · exact .inr (.inl f)
  · exact .inl f
  · exact .inr (.inr f)

private theorem role {A : X → Prop} (a : Block M A) :
    ∃ f : X → Fin 3, ∀ x, (A x ↔ Red (f x).val) ∧
      (A x → ∀ y, A y → M.L x y ≠ (f x).val) := by
  classical
  have pick (x : X) : ∃ d : Fin 3, (A x ↔ Red d.val) ∧
      (A x → ∀ y, A y → M.L x y ≠ d.val) := by
    by_cases e : A x
    · obtain ⟨d,r,n⟩ := a x e
      exact ⟨⟨d,by unfold Red at r; omega⟩,iff_of_true e r,fun _ ↦ n⟩
    exact ⟨0,iff_of_false e (by unfold Red; decide),fun h ↦ (e h).elim⟩
  exact Classical.axiomOfChoice pick

/-- Two directed paths sharing u. The first consists of successors of
x or y and the second of predecessors of x or y. -/
private theorem paths (ne : x ≠ y) (blue : ¬ Red (M.L x y)) :
    ∃ u v w r s, M.L y r = 1 ∧ M.L x v = 1 ∧ M.L y u = 1 ∧
      M.L r v = 1 ∧ M.L v u = 1 ∧ M.L u w = 1 ∧ M.L w s = 1 ∧
      M.L u x = 1 ∧ M.L w y = 1 ∧ M.L s x = 1 := by
  obtain ⟨u,xu,yu⟩ := both (.inr rfl) (.inl rfl) ne blue
  have ux : M.L u x = 1 := rev (.inr rfl) xu
  obtain ⟨v,xv,vu⟩ := complete (.inl rfl) ux
  obtain ⟨w,uw,wy⟩ := complete (.inl rfl) yu
  have yv : y ≠ v := fun e ↦ blue (.inl (e.symm ▸ xv))
  have xw : x ≠ w := fun e ↦ blue (.inl (e.symm ▸ wy))
  obtain ⟨r,yr,vr⟩ := both (.inl rfl) (.inr rfl) yv
    (sameRed M (.inl yu) (yu.trans vu.symm))
  obtain ⟨s,xs,ws⟩ := both (.inr rfl) (.inl rfl) xw
    (comparable M (.inl rfl) ux uw)
  exact ⟨u,v,w,r,s,yr,xv,yu,rev (.inr rfl) vr,vu,uw,ws,ux,wy,rev (.inr rfl) xs⟩

open Classical in
/-- The six-point construction can start in an arbitrary large part
of a specified fresh probe. The two auxiliary blocks themselves must
miss at least one of the test points at each coordinate. -/
theorem markedSix {I : Type*} [Finite I] {A B : I → X → Prop}
    (a : ∀ i, Block M (A i)) (d : ∀ i, Block M (B i))
    {p : Probe M} (fresh : p.Fresh) {P : X → Prop} (many : ∀ᶠ i in U X, P (p.val i)) :
    ∃ x y t l w r s, P x ∧ P y ∧
      M.L y r = 1 ∧ M.L x l = 1 ∧ M.L y t = 1 ∧
      M.L r l = 1 ∧ M.L l t = 1 ∧ M.L t w = 1 ∧ M.L w s = 1 ∧
      M.L t x = 1 ∧ M.L w y = 1 ∧ M.L s x = 1 ∧
      ∀ i, ∃ z ∈ ({x,t,l,w,r,s} : Finset X), ¬ A i z ∧ ¬ B i z := by
  classical
  choose f u using fun i ↦ role (a i)
  choose g v using fun i ↦ role (d i)
  let C (x : X) (i : I) := (f i x,g i x)
  have uniform : ∃ c, ∀ᶠ j in U X, C (p.val j) = c :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun _ ↦ ⟨_,rfl⟩)
  obtain ⟨c,e⟩ := uniform
  obtain ⟨i,⟨px,cx⟩,h⟩ := ((many.and e).and (labels p p)).exists
  obtain ⟨j,⟨py,cy⟩,g,k⟩ := ((many.and e).and (h.and (fresh (p.val i)))).exists
  let x := p.val i
  let y := p.val j
  have same : C x = C y := cx.trans cy.symm
  have ne : x ≠ y := Ne.symm k
  have blue : ¬ Red (M.L x y) := fun r ↦ rb r (freshBlue fresh) g
  obtain ⟨t,l,w,r,s,yr,xl,yt,rl,lt,tw,ws,tx,wy,sx⟩ := paths ne blue
  refine ⟨x,y,t,l,w,r,s,px,py,yr,xl,yt,rl,lt,tw,ws,tx,wy,sx,fun i ↦ ?_⟩
  let F : Finset X := {x,t,l,w,r,s}
  by_contra! no
  have avoid {P Q : X → Prop} {j : X → Fin 3}
      (p : P x) (q : Block M Q)
      (mark : ∀ z, (P z ↔ Red (j z).val) ∧ (P z → ∀ w, P w → M.L z w ≠ (j z).val))
      (eq : j x = j y) (all : ∀ z ∈ F, P z ∨ Q z) : False := by
    have z := (mark x).1.mp p
    have py := (mark y).1.mpr (eq ▸ z)
    have hf {w} (m : w ∈ F) (dir : M.L x w = (j x).val ∨ M.L y w = (j x).val) :
        Q w :=
      (all w m).resolve_left fun pw ↦ dir.elim ((mark x).2 p w pw)
        (fun h ↦ (mark y).2 py w pw (by rwa [← eq]))
    rcases z with sign|sign
    · have qt := hf (w := t) (by simp [F]) (.inr (yt.trans sign.symm))
      have ql := hf (w := l) (by simp [F]) (.inl (xl.trans sign.symm))
      have qr := hf (w := r) (by simp [F]) (.inr (yr.trans sign.symm))
      obtain ⟨_,h,m⟩ := q l ql
      rcases h with rfl|rfl
      · exact m t qt lt
      · exact m r qr (rev (.inl rfl) rl)
    · have back {a b : X} (e : M.L a b = 1) : M.L b a = (j x).val := by
        rw [sign]; exact rev (.inl rfl) e
      have qt := hf (w := t) (by simp [F]) (.inl (back tx))
      have qw := hf (w := w) (by simp [F]) (.inr (back wy))
      have qs := hf (w := s) (by simp [F]) (.inl (back sx))
      obtain ⟨_,h,m⟩ := q w qw
      rcases h with rfl|rfl
      · exact m s qs ws
      · exact m t qt (rev (.inl rfl) tw)
  have both (z) (m : z ∈ F) := or_iff_not_imp_left.mpr (no z m)
  rcases both x (by simp [F]) with h|h
  · exact avoid h (d i) (u i) (congrArg Prod.fst (congrFun same i)) both
  exact avoid h (a i) (v i) (congrArg Prod.snd (congrFun same i)) (fun z h ↦ (both z h).symm)

/-- Every finite family of supports at one end can be hit with six points.
Here finiteness is required only of the list, with repetitions allowed. -/
theorem sixHit [Nonempty X] (k : Blue b) {I : Type*} [Finite I]
    (list : I → Index M b) : ∃ F : Finset X, F.card ≤ 6 ∧
      ∀ i, ∃ z ∈ F, (list i).val z := by
  classical
  choose A B a d cover using fun i ↦ outsideSupport k (list i)
  obtain ⟨o⟩ := ‹Nonempty X›
  obtain ⟨p,fresh,_⟩ := extremeProbe (M := M) k (.inl rfl) o
  obtain ⟨x,_,t,l,w,r,s,_,_,_,_,_,_,_,_,_,_,_,_,test⟩ :=
    markedSix a d (fresh.fresh k) (P := fun _ ↦ True) (Eventually.of_forall fun _ ↦ trivial)
  let F : Finset X := {x,t,l,w,r,s}
  have size : F.card ≤ 6 := by
    unfold F
    repeat' first | apply (Finset.card_insert_le _ _).trans; apply Nat.succ_le_succ
    simp
  refine ⟨F,size,fun i ↦ ?_⟩
  obtain ⟨z,m,l,h⟩ := test i
  exact ⟨z,m,(cover i z).resolve_right (fun p ↦ p.elim l h)⟩

/-- A single fixed-anchor obstruction gives finite support count by
`finiteOfNoFixed`, so the new test applies to the entire list at once. -/
theorem atMostTwelve [Nonempty X] (k : Blue b) (no : ¬ FixedAnchor M b) :
    Finite (Index M b) ∧ Nat.card (Index M b) ≤ 12 := by
  have := finiteOfNoFixed k no
  obtain ⟨F,size,hit⟩ := sixHit k (id : Index M b → Index M b)
  have each (p : Probe M) (f : Far p b) : ∃ x ∈ F, p.support x :=
    hit ⟨p.support,p,f,rfl⟩
  obtain ⟨g,sur⟩ := fixedTargets k no each
  refine ⟨inferInstance,(Nat.card_le_card_of_surjective g sur).trans ?_⟩
  rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_fin,Fintype.card_coe]
  omega

end RACatalog.S0N2.RA79.UnsignedEnd
