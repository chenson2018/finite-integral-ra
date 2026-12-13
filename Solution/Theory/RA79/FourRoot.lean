/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.VariableExtension

/-! # A common root outside a varying pair of four ordered indices -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe
open Filter
universe u
variable {I X : Type u} {M : code.Rep X}

private theorem pairRoot (nr : ¬ RootInExtension M) (V : Ultrafilter I)
    (s t : I → X) (z : X)
    (a : ∀ᶠ i in V, ∀ᶠ j in V, Red (M.L (s i) (t j)))
    (b : ∀ᶠ i in V, ∀ᶠ j in V, ¬ Red (M.L (s j) (t i)))
    (c : ∀ᶠ i in V, ∀ᶠ _ in (V : Filter I), Red (M.L z (s i)))
    (d : ∀ᶠ i in V, ∀ᶠ _ in (V : Filter I), Red (M.L z (t i))) : False :=
  variableRoot nr V s t z (c.mono fun _ h ↦ h.exists.choose_spec)
    (d.mono fun _ h ↦ h.exists.choose_spec) a
    (b.mono fun _ h ↦ h.mono fun _ n r ↦ n (reverseRed M r))

private theorem liftTest (V : Ultrafilter I) (P : ℕ → Prop) (s t : I → X)
    (h : ∀ᶠ i in V, P (M.L (s i) (t i))) :
    P ((Extension.rep M V).L (Germ.ofFun s) (Germ.ofFun t)) := by
  obtain ⟨_,r,e⟩ := (h.and (Extension.labels M V s t)).exists
  exact (congrArg P e).mp r

private theorem tripleRoot (nr : ¬ RootInExtension M) (V : Ultrafilter I)
    (s t : I → I → X) (z : I → X)
    (a : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ k in V, Red (M.L (s i k) (t j k)))
    (b : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ k in V, ¬ Red (M.L (s j k) (t i k)))
    (c : ∀ᶠ i in V, ∀ᶠ _ in (V : Filter I), ∀ᶠ k in V, Red (M.L (z k) (s i k)))
    (d : ∀ᶠ i in V, ∀ᶠ _ in (V : Filter I), ∀ᶠ k in V, Red (M.L (z k) (t i k))) : False :=
  pairRoot (extendNoRoot nr V) V (fun i ↦ Germ.ofFun (s i)) (fun i ↦ Germ.ofFun (t i))
    (Germ.ofFun z)
    (a.mono fun i h ↦ h.mono fun j ↦ liftTest V Red (s i) (t j))
    (b.mono fun i h ↦ h.mono fun j ↦ liftTest V (fun l ↦ ¬ Red l) (s j) (t i))
    (c.mono fun i h ↦ h.mono fun _ ↦ liftTest V Red z (s i))
    (d.mono fun i h ↦ h.mono fun _ ↦ liftTest V Red z (t i))

theorem fourRoot0 (nr : ¬ RootInExtension M) (V : Ultrafilter I)
    (s t : I → I → I → X) (z : I → I → X)
    (a : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ l in V, Red (M.L (s i k l) (t j k l)))
    (b : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ l in V, ¬ Red (M.L (s j k l) (t i k l)))
    (c : ∀ᶠ i in V, ∀ᶠ _ in (V : Filter I), ∀ᶠ k in V, ∀ᶠ l in V,
      Red (M.L (z k l) (s i k l)))
    (d : ∀ᶠ i in V, ∀ᶠ _ in (V : Filter I), ∀ᶠ k in V, ∀ᶠ l in V,
      Red (M.L (z k l) (t i k l))) : False :=
  tripleRoot (extendNoRoot nr V) V (fun i k ↦ Germ.ofFun (s i k))
    (fun i k ↦ Germ.ofFun (t i k)) (fun k ↦ Germ.ofFun (z k))
    (a.mono fun i h ↦ h.mono fun j g ↦ g.mono fun k ↦ liftTest V Red (s i k) (t j k))
    (b.mono fun i h ↦ h.mono fun j g ↦ g.mono fun k ↦
      liftTest V (fun d ↦ ¬ Red d) (s j k) (t i k))
    (c.mono fun i h ↦ h.mono fun _ g ↦ g.mono fun k ↦ liftTest V Red (z k) (s i k))
    (d.mono fun i h ↦ h.mono fun _ g ↦ g.mono fun k ↦ liftTest V Red (z k) (t i k))

theorem fourRoot1 (nr : ¬ RootInExtension M) (V : Ultrafilter I)
    (s t : I → I → I → X) (z : I → I → X)
    (a : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ l in V, Red (M.L (s i j l) (t i k l)))
    (b : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ l in V, ¬ Red (M.L (s i k l) (t i j l)))
    (c : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ _ in (V : Filter I), ∀ᶠ l in V,
      Red (M.L (z i l) (s i j l)))
    (d : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ _ in (V : Filter I), ∀ᶠ l in V,
      Red (M.L (z i l) (t i j l))) : False := by
  obtain ⟨i,p,q,r,u⟩ := (a.and (b.and (c.and d))).exists
  exact tripleRoot nr V (s i) (t i) (z i) p q r u

theorem fourRoot2 (nr : ¬ RootInExtension M) (V : Ultrafilter I)
    (s t : I → I → I → X) (z : I → I → X)
    (a : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ l in V, Red (M.L (s i j k) (t i j l)))
    (b : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ l in V, ¬ Red (M.L (s i j l) (t i j k)))
    (c : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ _ in (V : Filter I),
      Red (M.L (z i j) (s i j k)))
    (d : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ _ in (V : Filter I),
      Red (M.L (z i j) (t i j k))) : False := by
  obtain ⟨i,p,q,r,u⟩ := (a.and (b.and (c.and d))).exists
  obtain ⟨j,e,f,g,h⟩ := (p.and (q.and (r.and u))).exists
  exact pairRoot nr V (s i j) (t i j) (z i j) e f g h

end RACatalog.S0N2.RA79.PageCover.Probe
