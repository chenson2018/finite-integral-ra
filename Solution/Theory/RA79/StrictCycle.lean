/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutOrder

/-! # A cyclic pattern of three strict half-graphs forces a root -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe
open Filter Deletion
universe u
variable {X : Type u} {M : code.Rep X} {x y m : Probe M} {b : ℕ}

namespace Cut
variable {I : Type u} {V : Ultrafilter I} {d : ℕ}

theorem loops {z : X} {s : I → X} (k : Blue b) (r : Red d)
    (h : ∀ᶠ i in V, M.L (s i) z = b) :
    ∃ w v : I → X, ∀ᶠ i in V, Loop M b d z (s i) (w i) (v i) := by
  have : Nonempty X := ⟨z⟩
  have e : ∀ᶠ i in V, ∃ p : X × X, Loop M b d z (s i) p.1 p.2 := by
    apply h.mono
    intro i a
    have ne : s i ≠ z := by
      intro eq
      rw [eq,M.L_self] at a
      omega
    obtain ⟨w,l,g⟩ := bracket M (rr r) k ne
    obtain ⟨v,f,u⟩ := middle M k (reverseRed M (l.symm ▸ rr r))
    exact ⟨(w,v),a,g,f,u,l⟩
  obtain ⟨p,t⟩ := Filter.skolem.mp e
  exact ⟨fun i ↦ (p i).1,fun i ↦ (p i).2,t⟩

theorem aligned {s t r p q : I → X} {a : ℕ}
    (h : ∀ᶠ i in V, ∀ᶠ j in V, M.L (s j) (t i) = b ∧ M.L (r j) (s i) = b ∧
      M.L (r i) (t j) = b ∧ M.L (t i) (t j) = b ∧ M.L (r i) (r j) = a ∧ M.L (t i) (r j) = d) :
    ∀ᶠ i in V, ∀ᶠ j in V, Pair M V b a d s t r p q i j := by
  have both {P Q : I → I → Prop} (f : ∀ᶠ i in V, ∀ᶠ j in V, P i j)
      (g : ∀ᶠ i in V, ∀ᶠ j in V, Q i j) : ∀ᶠ i in V, ∀ᶠ j in V, P i j ∧ Q i j :=
    (f.and g).mono fun _ e ↦ e.1.and e.2
  have all := both (uniform M V s p)
    (both (uniform M V t p)
    (both (uniform M V r p)
    (both (uniform M V s q)
    (both (uniform M V t q)
    (both (uniform M V r q)
    (both (uniform M V p s)
    (both (uniform M V p t)
    (both (uniform M V p r)
    (both (uniform M V q s)
    (both (uniform M V q t)
    (both (uniform M V q r) (h))))))))))))
  apply all.mono
  intro i e
  apply e.mono
  rintro j ⟨A,B,C,D,E,F,G,H,J,K,L,N,f,g,h,l,n,o⟩
  exact ⟨f,g,h,l,n,o,A,B,C,D,E,F,G,H,J,K,L,N⟩

end Cut


/-- Fix a high y beyond the varying probes in an ultrapower. For each m take
a return from this y around the blue four-cycle. The two possible internal
directions of m are excluded separately by the ordered tests. -/
theorem strictCycle (nr : ¬ RootInExtension M) (k : Blue b) (xy : Red (x.L y))
    (ym : Red (y.L m)) (mx : Red (m.L x)) (yx : y.L x = 7 - b) (my : m.L y = b)
    (xm : x.L m = 7 - b) (yy : y.L y = b) (mm : Blue (m.L m)) : False := by
  let V := U X
  let R := Extension.rep M V
  let e : X → Germ (V : Filter (Finset X)) X := Germ.const
  let f (s : Probe M) := e ∘ s.val
  let z : Germ (V : Filter (Finset X)) X := Germ.ofFun y.val
  have old (s t : Probe M) : ∀ᶠ i in V, ∀ᶠ j in V,
      R.L (f s i) (f t j) = s.L t :=
    (labels s t).mono fun i a ↦ a.mono fun j l ↦
      (Extension.preserves M V (s.val i) (t.val j)).trans l
  have last (s : Probe M) : ∀ᶠ i in V, R.L (f s i) z = s.L y :=
    (labels s y).mono fun i a ↦ Extension.label_eq M V (x := fun _ ↦ s.val i) (y := y.val) a
  have hit (s t : Probe M) : Cut.Hit R V (f s) (f t) ↔ Red (s.L t) := by
    constructor
    · intro h
      obtain ⟨_,a,c⟩ := ((old s t).and h).exists
      obtain ⟨_,g,u⟩ := (a.and c).exists
      rwa [← g]
    exact fun h ↦ (old s t).mono fun _ a ↦ a.mono fun _ l ↦ l.symm ▸ h
  have nz (s t : Probe M) (h : Blue (s.L t)) : ¬ Cut.Hit R V (f s) (f t) :=
    fun p ↦ rb ((hit s t).mp p) h rfl
  obtain ⟨w,v,l⟩ := Cut.loops k ym ((last m).mono fun _ a ↦ a.trans my)
  have t : Cut.Diagram R V b (m.L m) (y.L m) z (f x) (f y) (f m) w v := by
    refine ⟨extendNoRoot nr V,k,ym,(hit x y).mpr xy,nz y x (yx.symm ▸ br k),
      (hit y m).mpr ym,nz m y (my.symm ▸ k),(hit m x).mpr mx,nz x m (xm.symm ▸ br k),
      (last x).mono fun _ a ↦ reverseRed R (a.symm ▸ xy),
      (last y).mono fun _ a ↦ a.trans yy,l,Cut.aligned ?_⟩
    apply ((old y x).and ((old x m).and ((old m y).and
      ((old y y).and ((old m m).and (old y m)))))).mono
    rintro i ⟨a,c,d,g,h,r⟩
    apply (a.and (c.and (d.and (g.and (h.and r))))).mono
    rintro j ⟨A,C,D,G,H,T⟩
    exact ⟨(flip R (br k) (A.trans yx)).trans (bd k),
      (flip R (br k) (C.trans xm)).trans (bd k),D.trans my,G.trans yy,H,T⟩
  rcases (show m.L m = b ∨ m.L m = 7 - b by omega) with eq|eq
  · exact Cut.Diagram.rising (eq ▸ t)
  exact Cut.Diagram.falling (eq ▸ t)

end RACatalog.S0N2.RA79.PageCover.Probe
