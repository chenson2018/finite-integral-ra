/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ManyRoots

/-! # Joint roots for two varying families of samples -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe
open Filter Deletion
universe u
variable {X I : Type u} {M : code.Rep X}

theorem extendNoMany (nr : ¬ ManyRootExtension M) (V : Ultrafilter I) :
    ¬ ManyRootExtension (Extension.rep M V) := by
  intro get
  apply nr
  intro n
  obtain ⟨Y,R,f,inj,old,c,h⟩ := get n
  let e : X → Germ (V : Filter I) X := Germ.const
  have mono : Function.Injective e := fun x y eq ↦ (M.eq_zero_iff x y).mp
    ((Extension.preserves M V x y).symm.trans (((Extension.rep M V).eq_zero_iff _ _).mpr eq))
  exact ⟨Y,R,f ∘ e,inj.comp mono,fun x y ↦
    (old (e x) (e y)).trans (Extension.preserves M V x y),(Extension.copies M V).trans c,h⟩


theorem chooseMany (V : Ultrafilter I) {P : I → Prop} {Q : I → I → Prop}
    (p : ∀ᶠ i in V, P i) (q : ∀ᶠ i in V, ∀ᶠ j in V, Q i j) (n : ℕ) :
    ∃ f : Fin n → I, (∀ i, P (f i)) ∧ ∀ i j, i < j → Q (f i) (f j) := by
  induction n generalizing P with
  | zero => exact ⟨Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨i,h,l⟩ := (p.and q).exists
    obtain ⟨f,a,c⟩ := ih (p.and l)
    refine ⟨Fin.cons i f,?_,?_⟩
    · intro j
      cases j using Fin.cases
      · exact h
      exact (a _).1
    intro j k
    cases j using Fin.cases <;> cases k using Fin.cases
    · exact fun e ↦ (lt_irrefl _ e).elim
    · exact fun _ ↦ (a _).2
    · exact fun e ↦ (Fin.not_lt_zero _ e).elim
    exact fun e ↦ c _ _ (Fin.succ_lt_succ_iff.mp e)

def seen (M : code.Rep X) (V : Ultrafilter I) (f : I → X) (x : X) :=
  ∀ᶠ i in V, Red (M.L x (f i))

theorem varies (V : Ultrafilter I) (w : I → X) (ne : ∀ᶠ i in V, ∀ᶠ j in V, w i ≠ w j)
    (x : X) : ¬ ∀ᶠ i in V, w i = x := by
  intro h
  obtain ⟨_,a,b⟩ := (ne.and h).exists
  obtain ⟨_,c,d⟩ := (a.and h).exists
  exact c (b.trans d.symm)

theorem generalFrom (M : code.Rep X) (V : Ultrafilter I) (f : I → X) {Q : X → Prop}
    (q : ∀ᶠ i in V, Q (f i)) (moves : ∀ x, ¬ ∀ᶠ i in V, f i = x) :
    From M (seen M V f) Q := by
  have negative {p : I → Prop} (h : ¬ ∀ᶠ i in V, p i) : ∀ᶠ i in V, ¬ p i :=
    Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp h)
  intro F
  have tests : ∀ᶠ i in V, ∀ x ∈ F, seen M V f x ↔ Red (M.L x (f i)) := by
    apply (eventually_all_finset F).mpr
    intro x _
    by_cases h : seen M V f x
    · exact (show ∀ᶠ i in V, Red (M.L x (f i)) from h).mono fun _ r ↦ iff_of_true h r
    exact (negative h).mono fun _ r ↦ iff_of_false h r
  have escapes := (eventually_all_finset F).mpr fun x _ ↦ negative (moves x)
  obtain ⟨i,o,v,w⟩ := (escapes.and (q.and tests)).exists
  exact ⟨f i,fun m ↦ o _ m rfl,v,w⟩

theorem asymmetricMoves (V : Ultrafilter I) (s t : I → X)
    (a : ∀ᶠ i in V, ∀ᶠ j in V, Red (M.L (s i) (t j)))
    (b : ∀ᶠ i in V, ∀ᶠ j in V, ¬ Red (M.L (t i) (s j))) :
    (∀ x, ¬ ∀ᶠ i in V, s i = x) ∧ (∀ x, ¬ ∀ᶠ i in V, t i = x) := by
  constructor
  · intro x h
    obtain ⟨i,e,r⟩ := (h.and a).exists
    obtain ⟨j,p,n⟩ := (r.and b).exists
    obtain ⟨k,d,m⟩ := (h.and n).exists
    rw [d,← e] at m
    exact m (reverseRed M p)
  · intro x h
    obtain ⟨i,e,n⟩ := (h.and b).exists
    obtain ⟨j,m,r⟩ := (n.and a).exists
    obtain ⟨k,d,p⟩ := (h.and r).exists
    rw [d,← e] at p
    exact m (reverseRed M p)

theorem finiteFront (nr : ¬ ManyRootExtension M) (V : Ultrafilter I) :
    ∃ n : ℕ, ∀ (s t : I → X) (w : Fin n → X), Function.Injective w →
      (∀ k, ∀ᶠ i in V, Red (M.L (w k) (s i))) →
      (∀ k, ∀ᶠ i in V, Red (M.L (w k) (t i))) →
      (∀ᶠ i in V, ∀ᶠ j in V, Red (M.L (s i) (t j))) →
      (∀ᶠ i in V, ∀ᶠ j in V, ¬ Red (M.L (t i) (s j))) → False := by
  by_contra! no
  apply nr
  intro n
  obtain ⟨s,t,w,h,u,v,a,b,_⟩ := no n
  obtain ⟨f,g⟩ := asymmetricMoves V s t a b
  have left := generalFrom M V s (Q := seen M V t) a f
  have right := generalFrom M V t (Q := fun x ↦ ¬ seen M V s x)
    (b.mono fun _ m r ↦ (m.and r).exists.elim fun _ e ↦ e.1 e.2) g
  obtain ⟨x,y,c,d,o,p⟩ := left.sharedRoots (p := w) right u v
  exact ⟨X,M,id,Function.injective_id,fun _ _ ↦ rfl,FiniteCopies.refl,w,x,y,c,d,h,o,p⟩

theorem manyFront (nr : ¬ ManyRootExtension M) (V : Ultrafilter I) (s t w : I → X)
    (rs : ∀ᶠ i in V, ∀ᶠ j in V, Red (M.L (w i) (s j)))
    (rt : ∀ᶠ i in V, ∀ᶠ j in V, Red (M.L (w i) (t j)))
    (a : ∀ᶠ i in V, ∀ᶠ j in V, Red (M.L (s i) (t j)))
    (b : ∀ᶠ i in V, ∀ᶠ j in V, ¬ Red (M.L (t i) (s j)))
    (ne : ∀ᶠ i in V, ∀ᶠ j in V, w i ≠ w j) : False := by
  obtain ⟨f,g⟩ := asymmetricMoves V s t a b
  have left := generalFrom M V s (Q := seen M V t) a f
  have right := generalFrom M V t (Q := fun x ↦ ¬ seen M V s x)
    (b.mono fun _ m r ↦ (m.and r).exists.elim fun _ e ↦ e.1 e.2) g
  have both := generalFrom M V w (Q := fun x ↦ seen M V s x ∧ seen M V t x)
    (rs.and rt) (varies V w ne)
  apply nr (left.manyShared right _)
  intro F
  obtain ⟨x,o,p,_⟩ := both F
  exact ⟨x,o,p⟩

theorem manyBack (nr : ¬ ManyRootExtension M) (V : Ultrafilter I) (s t w : I → X)
    (rs : ∀ᶠ i in V, ∀ᶠ j in V, Red (M.L (s i) (w j)))
    (rt : ∀ᶠ i in V, ∀ᶠ j in V, Red (M.L (t i) (w j)))
    (a : ∀ᶠ i in V, ∀ᶠ j in V, Red (M.L (s i) (t j)))
    (b : ∀ᶠ i in V, ∀ᶠ j in V, ¬ Red (M.L (t i) (s j)))
    (ne : ∀ᶠ i in V, ∀ᶠ j in V, w i ≠ w j) : False := by
  obtain ⟨f,g⟩ := asymmetricMoves V s t a b
  have left := generalFrom M V s (Q := fun x ↦ seen M V t x ∧ seen M V w x) (a.and rs) f
  have right := generalFrom M V t (Q := fun x ↦ ¬ seen M V s x ∧ seen M V w x)
    ((b.mono fun _ m r ↦ (m.and r).exists.elim fun _ e ↦ e.1 e.2).and rt) g
  have u := generalFrom M V w (Q := fun _ ↦ True) (Eventually.of_forall fun _ ↦ trivial)
    (varies V w ne)
  exact nr (manySuccessors left right u.limit)

end RACatalog.S0N2.RA79.PageCover.Probe
