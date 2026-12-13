/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.VariableRoot

/-! # Shared limiting neighbours for asymmetric iterated red tests -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe
open Filter
universe u
variable {X I : Type u} {M : code.Rep X}

theorem extendNoRoot (nr : ¬ RootInExtension M) (V : Ultrafilter I) :
    ¬ RootInExtension (Extension.rep M V) := by
  rintro ⟨Y,R,f,inj,old,c,h⟩
  let e : X → Germ (V : Filter I) X := Germ.const
  have mono : Function.Injective e := fun x y eq ↦ (M.eq_zero_iff x y).mp
    ((Extension.preserves M V x y).symm.trans (((Extension.rep M V).eq_zero_iff _ _).mpr eq))
  exact nr ⟨Y,R,f ∘ e,inj.comp mono,fun x y ↦
    (old (e x) (e y)).trans (Extension.preserves M V x y),(Extension.copies M V).trans c,h⟩

theorem variableBack (nr : ¬ RootInExtension M) (V : Ultrafilter I) (s t w : I → X)
    (rs : ∀ᶠ i in V, ∀ᶠ j in V, Red (M.L (s i) (w j)))
    (rt : ∀ᶠ i in V, ∀ᶠ j in V, Red (M.L (t i) (w j)))
    (a : ∀ᶠ i in V, ∀ᶠ j in V, Red (M.L (s i) (t j)))
    (b : ∀ᶠ i in V, ∀ᶠ j in V, ¬ Red (M.L (t i) (s j))) : False := by
  let R := Extension.rep M V
  let e : X → Germ (V : Filter I) X := Germ.const
  let z : Germ (V : Filter I) X := Germ.ofFun w
  have root (x : X) (h : ∀ᶠ j in V, Red (M.L x (w j))) : Red (R.L z (e x)) := by
    obtain ⟨j,r,l⟩ := (h.and (Extension.labels M V (fun _ ↦ x) w)).exists
    exact reverseRed R ((congrArg Red l).mp r)
  exact variableRoot (extendNoRoot nr V) V (e ∘ s) (e ∘ t) z
    (rs.mono fun _ ↦ root _) (rt.mono fun _ ↦ root _)
    (a.mono fun i h ↦ h.mono fun j r ↦
      (congrArg Red (Extension.preserves M V (s i) (t j))).mpr r)
    (b.mono fun i h ↦ h.mono fun j n r ↦
      n ((congrArg Red (Extension.preserves M V (t i) (s j))).mp r))

end RACatalog.S0N2.RA79.PageCover.Probe
