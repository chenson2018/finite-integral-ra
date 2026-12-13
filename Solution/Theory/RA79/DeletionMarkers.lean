/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.DeletionClasses

/-!
# Cyclic completions locate the blue cut

A marker is a cyclic completer in the deleted block with both blue
directions into a given piece. For a fixed high pair there is an initial
segment containing no marker that is free and has the first role.
Compare two such pairs with opposite roles. On this initial segment
they induce the same colouring of the core.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.Deletion.Sum
variable {X I : Type*} [LinearOrder I] {M : code.Rep X} {a b d : ℕ} {x y z : X} {S : Sum M I}

/-- The blue cut of t passes through piece j. -/
def Located (S : Sum M I) (t : X) (j : I) :=
  ∀ b, Blue b → ∃ y, ¬ S.A y ∧ S.i y = j ∧ M.L t y = b

def Pair.Clear (P : S.Pair 3) (j : I) :=
  ∀ t, S.Has t P.d → P.Free t → ¬ S.Located t j

variable {j l : I} {t : X}
theorem Pair.clearBelow (P : S.Pair 3) (u : S.Has t P.d) (p : P.Free t)
    (c : S.Located t j) (e : l < j) : P.Clear l := by
  intro s v q h
  obtain ⟨x,o,m,f⟩ := h _ (.inl rfl)
  obtain ⟨y,w,n,g⟩ := c _ (.inr rfl)
  exact P.separated v q u p o w (.inl ⟨rfl,by rw [m,n]; exact e⟩) f
    (flip M (.inr rfl) g)

theorem Pair.tail (P : S.Pair 3) (i : I) : ∃ j, ∀ l < j, P.Clear l := by
  by_cases h : ∃ j, ¬ P.Clear j
  · obtain ⟨j,n⟩ := h
    unfold Clear at n
    push Not at n
    obtain ⟨t,u,p,c⟩ := n
    exact ⟨j,fun _ e ↦ P.clearBelow u p c e⟩
  · exact ⟨i,fun l _ ↦ by_contra fun n ↦ h ⟨l,n⟩⟩

theorem Core.located (o : S.Core x) (u : S.Has t d) (tx : M.L x t = d) :
    S.Located t (S.i x) := by
  intro b k
  obtain ⟨P,r,f⟩ := o.omitted k u.red
  rw [← r] at u tx
  have g := (P.cover o.1.1).resolve_left f
  refine P.two u (P.freeOf u g tx) o.1 tx g fun y _ l v ↦ ?_
  have n := o.side P g
  have e := (P.second.triangle u.red l g v).1
  have h := u.red
  unfold Red at h
  omega

theorem Pair.sees {P : S.Pair 3} (p : P.Clear (S.i x))
    (v : S.Active x) (u : S.Has t P.d) (e : M.L x t = P.d)
    (c : S.Located t (S.i x)) : Red (P.f x) :=
  (P.cover v.1).resolve_right fun g ↦ p t u (P.freeOf u g e) c

theorem Core.complete (o : S.Core x) (v : S.Core y) (r : Red d) (l : M.L x y = d) :
    ∃ t, S.A t ∧ M.L y t = d ∧ M.L x t = 3-d := by
  obtain ⟨t,f,g⟩ := Deletion.complete r l
  refine ⟨t,?_,f,rev r g⟩
  by_contra n
  have a : S.Active t := ⟨n,x,o.1.1,g.symm ▸ r⟩
  have h : S.Core t := by
    refine ⟨a,fun m p ↦ ?_⟩
    have q := p.red
    by_cases e : m = d
    · exact o.2 _ (p.turn o.1 (g.trans e.symm))
    · exact v.2 _ (p.turn v.1 ((rev r f).trans (by unfold Red at r q; omega)))
  obtain ⟨P,_,p⟩ := o.contact (.inl rfl) r
  have w : Red (P.f x) := p.symm ▸ rr r
  have j := (o.split v (l.symm ▸ r) P).mp w
  have i := (o.split h (reverseRed M (g.symm ▸ r)) P).mp w
  exact j ((v.split h (f.symm ▸ r) P).mpr i)

theorem Ordinary.located (o : S.Ordinary a x) (u : S.Has t d)
    (n : a ≠ d) (tx : M.L x t = d)
    (none : ∀ y, S.i y = S.i x → ¬ S.Core y) : S.Located t (S.i x) := by
  intro b k
  obtain ⟨P,e⟩ := roleProfile o.1 k u.red
  rw [← e] at u tx n
  have g := (P.cover o.1.1).resolve_left (o.other P n.symm)
  refine P.two u (P.freeOf u g tx) o.1 tx g fun y v l s ↦ ?_
  have r := u.red
  have m := S.same v.1 o.1.1 (reverseRed M (l.symm ▸ r))
  apply none y m
  refine ⟨v,fun c h ↦ ?_⟩
  have q := h.red
  by_cases eq : c = P.d
  · exact P.disjoint v (h.all P eq.symm) s
  · have p := h.turn o.1 ((rev r l).trans (show 3-P.d = c by unfold Red at q r; omega))
    have f := o.unique p
    unfold Red at q r
    omega

variable {P Q : S.Pair 3}

theorem Pair.coreExists (p : P.Clear j) (q : Q.Clear j) (ne : P.d ≠ Q.d)
    (o : S.Active x) (i : S.i x = j) :
    ∃ z, S.i z = j ∧ S.Core z := by
  subst j
  by_contra! no
  have find {y} (v : S.Active y) (l : S.i y = S.i x) :
      S.Ordinary P.d y ∨ S.Ordinary Q.d y := by
    by_contra! h
    apply no y l
    refine ⟨v,fun d m ↦ ?_⟩
    have a := P.first.red
    have b := Q.first.red
    have c := m.red
    have d₁ : d = P.d ∨ d = Q.d := by unfold Red at a b c; omega
    rcases d₁ with rfl|rfl
    · exact h.1 m
    · exact h.2 m
  obtain ⟨y,i₁,v⟩ : ∃ y, S.i y = S.i x ∧ S.Ordinary P.d y := by
    rcases find o rfl with h|h
    · exact ⟨x,rfl,h⟩
    obtain ⟨y,v,l⟩ := o.full h.red
    have t := h.turn v l
    have a := P.first.red
    have b := Q.first.red
    rw [show 3-Q.d = P.d by unfold Red at a b; omega] at t
    exact ⟨y,S.same v.1 o.1 (reverseRed M (l.symm ▸ h.red)),t⟩
  obtain ⟨z,w,l⟩ := v.1.full v.red
  have a := P.first.red
  have b := Q.first.red
  have e : 3-P.d = Q.d := by unfold Red at a b; omega
  have m := v.turn w l
  rw [e] at m
  have i₂ := (S.same w.1 v.1.1 (reverseRed M (l.symm ▸ a))).trans i₁
  obtain ⟨t,f,g⟩ := complete a l
  have u : S.A t := by
    by_contra n
    have o' : S.Active t := ⟨n,y,v.1.1,g.symm ▸ a⟩
    rcases find o' ((S.same n v.1.1 (g.symm ▸ a)).trans i₁) with h|h
    · exact ne (v.unique (h.turn v.1 g) |>.symm.trans e)
    · have l' := m.unique (h.turn m.1 ((rev a f).trans e))
      unfold Red at b
      omega
  have c := S.roleRed t
  by_cases h : S.role t = P.d
  · have r : S.Has t P.d := ⟨u,h⟩
    have cut := m.located r ne.symm f (fun _ p ↦ no _ (p.trans i₂))
    exact m.other P ne (Pair.sees (i₂.symm ▸ p) w r f cut)
  · have r : S.Has t Q.d := ⟨u,by unfold Red at a b c; omega⟩
    have cut := v.located r ne ((rev a g).trans e) (fun _ p ↦ no _ (p.trans i₁))
    exact v.other Q ne.symm (Pair.sees (i₁.symm ▸ q) v.1 r ((rev a g).trans e) cut)

theorem Pair.includeCore (p : P.Clear (S.i x)) (q : Q.Clear (S.i x)) (ne : P.d ≠ Q.d)
    (o : S.Core x) (m : Red (Q.f x)) : Red (P.f x) := by
  have a := P.first.red
  have b := Q.first.red
  obtain ⟨y,v,l⟩ := o.next b
  obtain ⟨t,u,f,g⟩ := o.complete v b l
  have i := S.same o.1.1 v.1.1 (l.symm ▸ b)
  have c := S.roleRed t
  by_cases h : S.role t = Q.d
  · have r : S.Has t Q.d := ⟨u,h⟩
    exact ((o.split v (l.symm ▸ b) Q).mp m
      (Pair.sees (i ▸ q) v.1 r f (v.located r f))).elim
  · have r : S.Has t P.d := ⟨u,by unfold Red at a b c; omega⟩
    rw [show 3-Q.d = P.d by unfold Red at a b; omega] at g
    exact Pair.sees p o.1 r g (o.located r g)

theorem Pair.marker (p : P.Clear j) (q : Q.Clear j) (ne : P.d ≠ Q.d)
    (o : S.Active x) (i : S.i x = j) :
    ∃ y t, S.i y = j ∧ S.Core y ∧ S.Has t P.d ∧ M.L y t = P.d ∧ Red (Q.f y) := by
  obtain ⟨u,iu,cu⟩ := Pair.coreExists p q ne o i
  have a := P.first.red
  have b := Q.first.red
  obtain ⟨y,e,v,m⟩ : ∃ y, S.i y = j ∧ S.Core y ∧ Red (Q.f y) := by
    by_cases h : Red (Q.f u)
    · exact ⟨u,iu,cu,h⟩
    obtain ⟨y,v,l⟩ := cu.next b
    have r : Red (M.L u y) := l.symm ▸ b
    exact ⟨y,(S.same cu.1.1 v.1.1 r).symm.trans iu,v,
      (v.split cu (reverseRed M r) Q).mpr h⟩
  obtain ⟨z,w,l⟩ := v.next b
  obtain ⟨t,h,f,g⟩ := v.complete w b l
  have k := (S.same v.1.1 w.1.1 (l.symm ▸ b)).symm.trans e
  have c := S.roleRed t
  have n : S.role t ≠ Q.d := by
    intro eq
    have r : S.Has t Q.d := ⟨h,eq⟩
    exact (v.split w (l.symm ▸ b) Q).mp m
      (Pair.sees (k.symm ▸ q) w.1 r f (w.located r f))
  exact ⟨y,t,e,v,⟨h,by unfold Red at a b c; omega⟩,
    g.trans (by unfold Red at a b; omega),m⟩

end RACatalog.S0N2.RA79.Deletion.Sum
