/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.VariableExtension

/-! # Ordered red tests with a fixed point beyond the samples -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe.Cut
open Filter Deletion
universe u
variable {X I : Type u} {M : code.Rep X} {V : Ultrafilter I}
  {x y m w v : I → X} {z : X} {b a d : ℕ}

def Hit (M : code.Rep X) (V : Ultrafilter I) (s t : I → X) :=
  ∀ᶠ i in V, ∀ᶠ j in V, Red (M.L (s i) (t j))

theorem miss (n : ¬ Hit M V x y) :
    ∀ᶠ i in V, ∀ᶠ j in V, ¬ Red (M.L (x i) (y j)) :=
  (Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp n)).mono fun _ h ↦
    Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp h)

theorem uniform (M : code.Rep X) (V : Ultrafilter I) (s t : I → X) :
    ∀ᶠ i in V, ∀ᶠ j in V, Red (M.L (s i) (t j)) ↔ Hit M V s t := by
  by_cases h : Hit M V s t
  · exact Eventually.mono h fun _ e ↦ e.mono fun _ r ↦ iff_of_true r h
  exact (miss h).mono fun _ e ↦ e.mono fun _ r ↦ iff_of_false r h

theorem back (nr : ¬ RootInExtension M) (r : Hit M V x y) (n : ¬ Hit M V y x)
    (u : Hit M V x m) (v : Hit M V y m) : False :=
  variableBack nr V x y m u v r (miss n)

theorem front (nr : ¬ RootInExtension M) (r : Hit M V x y) (n : ¬ Hit M V y x)
    (u : Hit M V m x) (v : Hit M V m y) : False := by
  obtain ⟨i,p,q⟩ := (Eventually.and u v).exists
  exact variableRoot nr V x y (m i) p q r (miss n)

theorem fixed (nr : ¬ RootInExtension M) (r : Hit M V x y) (n : ¬ Hit M V y x)
    (u : ∀ᶠ i in V, Red (M.L z (x i))) (v : ∀ᶠ i in V, Red (M.L z (y i))) : False :=
  variableRoot nr V x y z u v r (miss n)

/-- A finite ordered sample with two earlier and two later positions. -/
theorem five {p : I → Prop} {q : I → I → Prop} (l : ∀ᶠ i in V, p i)
    (t : ∀ᶠ i in V, ∀ᶠ j in V, q i j) :
    ∃ g h i k r, p i ∧ q g h ∧ q g i ∧ q h i ∧ q h k ∧ q i k ∧ q i r ∧ q k r := by
  obtain ⟨g,a⟩ := t.exists
  obtain ⟨h,gh,c⟩ := (a.and t).exists
  obtain ⟨i,hi,gi,pi,e⟩ := (c.and (a.and (l.and t))).exists
  obtain ⟨k,ik,hk,f⟩ := (e.and (c.and t)).exists
  obtain ⟨r,ir,kr⟩ := (e.and f).exists
  exact ⟨g,h,i,k,r,pi,gh,gi,hi,hk,ik,ir,kr⟩

/-- All comparisons needed on a strict pair of indices. -/
structure Pair (M : code.Rep X) (V : Ultrafilter I) (b a d : ℕ)
    (x y m w v : I → X) (i j : I) : Prop where
  xy : M.L (x j) (y i) = b
  mx : M.L (m j) (x i) = b
  my : M.L (m i) (y j) = b
  yy : M.L (y i) (y j) = b
  mm : M.L (m i) (m j) = a
  ym : M.L (y i) (m j) = d
  xw : Red (M.L (x i) (w j)) ↔ Hit M V x w
  yw : Red (M.L (y i) (w j)) ↔ Hit M V y w
  mw : Red (M.L (m i) (w j)) ↔ Hit M V m w
  xv : Red (M.L (x i) (v j)) ↔ Hit M V x v
  yv : Red (M.L (y i) (v j)) ↔ Hit M V y v
  mv : Red (M.L (m i) (v j)) ↔ Hit M V m v
  wx : Red (M.L (w i) (x j)) ↔ Hit M V w x
  wy : Red (M.L (w i) (y j)) ↔ Hit M V w y
  wm : Red (M.L (w i) (m j)) ↔ Hit M V w m
  vx : Red (M.L (v i) (x j)) ↔ Hit M V v x
  vy : Red (M.L (v i) (y j)) ↔ Hit M V v y
  vm : Red (M.L (v i) (m j)) ↔ Hit M V v m

structure Loop (M : code.Rep X) (b d : ℕ) (z m w v : X) : Prop where
  up : M.L m z = b
  top : M.L z w = b
  side : M.L w v = b
  low : M.L v m = b
  sign : M.L m w = 3 - d

structure Diagram (M : code.Rep X) (V : Ultrafilter I) (b a d : ℕ) (z : X)
    (x y m w v : I → X) : Prop where
  nr : ¬ RootInExtension M
  blue : Blue b
  red : Red d
  xy : Hit M V x y
  yx : ¬ Hit M V y x
  ym : Hit M V y m
  my : ¬ Hit M V m y
  mx : Hit M V m x
  xm : ¬ Hit M V x m
  xz : ∀ᶠ i in V, Red (M.L z (x i))
  yz : ∀ᶠ i in V, M.L (y i) z = b
  loop : ∀ᶠ i in V, Loop M b d z (m i) (w i) (v i)
  pair : ∀ᶠ i in V, ∀ᶠ j in V, Pair M V b a d x y m w v i j

theorem Diagram.sample (t : Diagram M V b a d z x y m w v) :
    let Q := Pair M V b a d x y m w v
    ∃ g h i k r, Loop M b d z (m i) (w i) (v i) ∧
      M.L (y g) z = b ∧ M.L (y h) z = b ∧ M.L (m h) z = b ∧ M.L (y k) z = b ∧ M.L (m r) z = b ∧
      Q g h ∧ Q g i ∧ Q h i ∧ Q h k ∧ Q i k ∧ Q i r ∧ Q k r := by
  have test := t.yz.and t.loop
  have aux := t.pair.and test
  have full := aux.mono fun i u ↦ (u.1.and test).mono fun _ e ↦ And.intro e.1 (And.intro u.2 e.2)
  obtain ⟨g,h,i,k,r,l,gh,gi,hi,hk,ik,ir,kr⟩ := five t.loop full
  exact ⟨g,h,i,k,r,l,gh.2.1.1,hi.2.1.1,hi.2.1.2.up,ik.2.2.1,ir.2.2.2.up,
    gh.1,gi.1,hi.1,hk.1,ik.1,ir.1,kr.1⟩

end RACatalog.S0N2.RA79.PageCover.Probe.Cut
