/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PageFinite

/-!
# Four limits from splitting a family of pages

Complete both steps of a red path between points of one type.
The four resulting supports have prescribed roles where consecutive
supports overlap. If the two original supports contain the cover,
the two new supporting edges cross between them in opposite directions.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion Filter

variable {X : Type*} {M : code.Rep X} {A B C D : X → Prop}

/-- At a point shared by two supports, arrows in the first support
can only leave the point, and arrows in the second can only enter it. -/
def Junction (M : code.Rep X) (A C : X → Prop) :=
  ∀ u, A u → C u → ∀ v, (A v → M.L v u ≠ 1) ∧ (C v → M.L u v ≠ 1)

structure Grid (M : code.Rep X) (A B C D : X → Prop) : Prop where
  disjoint : ∀ u, A u → ¬ B u
  triple : ∀ u, A u ∨ B u → C u → ¬ D u
  ac : Junction M A C
  cb : Junction M C B
  bd : Junction M B D
  da : Junction M D A

private theorem finish {x t : X} (e : M.L x t = 1) :
    ∃ z, M.L t z = 1 ∧ M.L z x = 1 := by
  have r := rev (.inl rfl) e
  apply redPath M (.inl rfl) _ (by omega)
  rintro rfl
  rw [M.L_self] at e
  contradiction

private theorem junction {x z u v : X} (zx : M.L z x = 1)
    (p : Red (M.L u x)) (q : Red (M.L u z)) :
    (Red (M.L v x) → M.L v u ≠ 1) ∧ (Red (M.L v z) → M.L u v ≠ 1) := by
  obtain ⟨xu,uz⟩ := redTriangle M zx (reverseRed M q) (reverseRed M p)
  constructor
  · intro r vu
    exact sameRed M (.inl vu) (vu.trans xu.symm) r
  · intro r uv
    exact comparable M (.inl rfl) uv uz r

private theorem agree {f : Filter (Finset X)} {U : Ultrafilter (Finset X)}
    (eq : f = U) (z : Finset X → X) (u : X) :
    ∀ᶠ G in f, ((∀ᶠ H in f, Red (M.L u (z H))) ↔ Red (M.L u (z G))) := by
  subst f
  by_cases h : ∀ᶠ H in U, Red (M.L u (z H))
  · exact h.mono fun _ r ↦ iff_of_true h r
  have m : ∀ᶠ H in U, ¬ Red (M.L u (z H)) :=
    Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp h)
  exact m.mono fun _ r ↦ iff_of_false h r

theorem gridOfDiagram {e f : X × X} (dis : ∀ u, A u → ¬ B u)
    (diag : ∀ G : Finset X, ∃ x t, Diagram M A G e f x t ∧
      ∀ w ∈ G, ∀ i j, i < j → (B w ↔ Red (M.L w (t i j)))) :
    ∃ C D, Limit M C ∧ Limit M D ∧ Grid M A B C D := by
  classical
  choose x t p q using diag
  let a G := x G 0
  let b G := t G 0 1
  let y G := x G 1
  choose z bz za using fun G ↦ finish ((p G).path 0 1 (by decide)).1
  choose r yr rb using fun G ↦ finish ((p G).path 0 1 (by decide)).2
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let l : Filter (Finset X) := U
  have : l.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  let support (s : Finset X → X) (u : X) := ∀ᶠ G in l, Red (M.L u (s G))
  have test (F : Finset X) : ∃ G, ∀ u ∈ F,
      (A u ↔ Red (M.L u (a G))) ∧ (B u ↔ Red (M.L u (b G))) ∧
      M.L u (y G) = M.L u (a G) ∧ (support z u ↔ Red (M.L u (z G))) ∧
      (support r u ↔ Red (M.L u (r G))) := by
    apply Eventually.exists (f := l)
    apply (eventually_all_finset F).mpr
    intro u m
    have large : ∀ᶠ G in l, F ⊆ G :=
      (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
    filter_upwards [large, agree (f := l) (U := U) rfl z u,
      agree (f := l) (U := U) rfl r u] with G s hz hr
    exact ⟨((p G).sample u (s m) 0 1 (by decide)).2.2.2.2.1,
      q G u (s m) 0 1 (by decide),
      ((p G).sample u (s m) 1 2 (by decide)).2.2.1,hz,hr⟩
  refine ⟨support z,support r,?_,?_,dis,?_,?_,?_,?_,?_⟩
  · intro F
    obtain ⟨G,h⟩ := test F
    refine ⟨z G,fun m ↦ ?_,fun u m ↦ (h u m).2.2.2.1⟩
    obtain ⟨i,j,_⟩ := h _ m
    exact dis _ (i.mpr (.inl (za G))) (j.mpr (reverseRed M (.inl (bz G))))
  · intro F
    obtain ⟨G,h⟩ := test F
    refine ⟨r G,fun m ↦ ?_,fun u m ↦ (h u m).2.2.2.2⟩
    obtain ⟨i,j,k,_⟩ := h _ m
    rw [← k] at i
    exact dis _ (i.mpr (reverseRed M (.inl (yr G)))) (j.mpr (.inl (rb G)))
  · intro u h c d
    obtain ⟨G,tst⟩ := test {u}
    obtain ⟨i,j,k,m,n⟩ := tst u (by simp)
    rcases h with a'|b'
    · have ux := i.mp a'
      have xu := (redTriangle M (za G) (reverseRed M (m.mp c)) (reverseRed M ux)).1
      have uy := (redTriangle M (yr G) (reverseRed M (k.symm ▸ ux : Red (M.L u (y G))))
        (reverseRed M (n.mp d))).2
      have e : M.L u (a G) = 2 := rev (.inl rfl) xu
      change M.L u (y G) = 1 at uy
      omega
    have ub := j.mp b'
    have ut := (redTriangle M (bz G) (reverseRed M ub) (reverseRed M (m.mp c))).2
    have tu := (redTriangle M (rb G) (reverseRed M (n.mp d)) (reverseRed M ub)).1
    have := rev (.inl rfl) tu
    omega
  all_goals
    intro u i j v
    obtain ⟨G,h⟩ := test {u,v}
    obtain ⟨au,bu,yu,cu,du⟩ := h u (by simp)
    obtain ⟨av,bv,yv,cv,dv⟩ := h v (by simp)
  · rw [av,cv]
    exact junction (za G) (au.mp i) (cu.mp j)
  · rw [cv,bv]
    exact junction (bz G) (cu.mp i) (bu.mp j)
  · rw [bv,dv]
    exact junction (rb G) (bu.mp i) (du.mp j)
  · rw [dv,av,← yv]
    rw [← yu] at au
    exact junction (yr G) (du.mp i) (au.mp j)

variable {F : Finset X}

def Supports (M : code.Rep X) (F : Finset X) (A : X → Prop) :=
  ∃ u ∈ F, ∃ v ∈ F, M.L u v = 1 ∧ A u ∧ A v

/-- A supporting edge in C must start outside A and end outside B. -/
theorem crossing (ac : Junction M A C) (cb : Junction M C B)
    (edge : Supports M F C) :
    ∃ u ∈ F, ∃ v ∈ F, M.L u v = 1 ∧ C u ∧ C v ∧ ¬ A u ∧ ¬ B v := by
  obtain ⟨u,i,v,j,e,c,d⟩ := edge
  exact ⟨u,i,v,j,e,c,d,fun a ↦ (ac u a c v).2 d e,fun b ↦ (cb v d b u).1 c e⟩

/-- Four limits for the given cover, with crossings in both directions
if the first two contain the cover between them. -/
theorem richGrid {P : X → Prop} (rich : Rich M P)
    (cov : ∀ z, ∃ i ∈ F, ∃ j ∈ F, M.L i j = 1 ∧ M.L j z = 1 ∧ M.L z i = 1) :
    ∃ A B C D, (∀ u, P u → A u) ∧ Grid M A B C D ∧
      Limit M A ∧ Limit M B ∧ Limit M C ∧ Limit M D ∧
      Supports M F A ∧ Supports M F B ∧
      (∃ u ∈ F, ∃ v ∈ F, M.L u v = 1 ∧ C u ∧ C v ∧ ¬ A u ∧ ¬ B v) ∧
      (∃ u ∈ F, ∃ v ∈ F, M.L u v = 1 ∧ D u ∧ D v ∧ ¬ B u ∧ ¬ A v) := by
  obtain ⟨A,B,l,m,s,dis,a,i,b,j,u,k,v,h,ab,uv,p,q,r,t,diag⟩ := richPair rich cov
  obtain ⟨C,D,n,o,g⟩ := gridOfDiagram dis diag
  have edge (T) (lim : Limit M T) : Supports M F T := by
    obtain ⟨z,_,e⟩ := lim F
    obtain ⟨x,hx,y,hy,xy,yz,zx⟩ := cov z
    exact ⟨x,hx,y,hy,xy,(e x hx).mpr (reverseRed M (.inl zx)),(e y hy).mpr (.inl yz)⟩
  exact ⟨A,B,C,D,s,g,l,m,n,o,⟨a,i,b,j,ab,p,q⟩,⟨u,k,v,h,uv,r,t⟩,
    crossing g.ac g.cb (edge C n),crossing g.bd g.da (edge D o)⟩

end RACatalog.S0N2.RA79.PageCover
