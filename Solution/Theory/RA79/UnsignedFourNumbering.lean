/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.UnsignedInvariant
public import Mathlib.Data.Fin.VecNotation

/-! # The three numberings of the high targets on four supports -/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Deletion PageCover Function

def Canonical (H : Fin 4 → Fin 4 × Fin 4) : Prop :=
  H = ![(1,2),(0,3),(3,1),(2,0)] ∨ H = ![(1,1),(2,3),(3,0),(0,2)] ∨
  H = ![(1,2),(2,3),(3,0),(0,1)]

def der : Fin 9 → Fin 4 → Fin 4 :=
  ![![1,0,3,2], ![1,2,3,0], ![1,3,0,2], ![2,0,3,1], ![2,3,0,1],
    ![2,3,1,0], ![3,0,1,2], ![3,2,0,1], ![3,2,1,0]]

theorem derangements (f : Fin 4 → Fin 4) (inj : Injective f) (free : ∀ i, f i ≠ i) :
    ∃ k, f = der k := by
  have all : ∀ a b c d : Fin 4, a ≠ 0 → b ≠ 1 → c ≠ 2 → d ≠ 3 →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∃ k, der k 0 = a ∧ der k 1 = b ∧ der k 2 = c ∧ der k 3 = d := by decide +kernel
  obtain ⟨k,h⟩ := all _ _ _ _ (free 0) (free 1) (free 2) (free 3)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  refine ⟨k,Eq.symm (funext ?_)⟩
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact h

private def forms : Fin 3 → Fin 4 → Fin 4 × Fin 4 :=
  ![![(1,2),(0,3),(3,1),(2,0)], ![(1,1),(2,3),(3,0),(0,2)], ![(1,2),(2,3),(3,0),(0,1)]]

private theorem canonicalForm (i : Fin 3) : Canonical (forms i) := by
  revert i
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨.inl rfl,.inr (.inl rfl),.inr (.inr rfl)⟩

/-- Start at a coincidence when one exists, then visit the first target.
The second target of that new row always comes last. -/
private def order (U V : Fin 4 → Fin 4) : Fin 4 → Fin 4 :=
  let i := if U 1 = V 1 then 1 else if U 2 = V 2 then 2 else if U 3 = V 3 then 3 else 0
  ![i,U i,if V i = U i then U (U i) else V i,V (U i)]

private theorem check : ∀ u v : Fin 9,
    let U := der u
    let V := der v
    let p := order U V
    (∀ i j, i ≠ j → U i = j ∨ V i = j ∨ U j = i ∨ V j = i) →
    (∀ i j, p i = p j → i = j) ∧
    ∃ k, ∀ i, U (p i) = p (forms k i).1 ∧ V (p i) = p (forms k i).2 := by
  decide +kernel

private theorem normalize {I : Type*} [Fintype I] (size : Fintype.card I = 4)
    (U V : I → I) (hu : Injective U) (hv : Injective V)
    (fu : ∀ i, U i ≠ i) (fv : ∀ i, V i ≠ i)
    (cover : ∀ i j, i ≠ j → U i = j ∨ V i = j ∨ U j = i ∨ V j = i) :
    ∃ s : Fin 4 ≃ I, Canonical (fun i ↦ (s.symm (U (s i)),s.symm (V (s i)))) := by
  let e := (Fintype.equivFinOfCardEq size).symm
  have number (T : I → I) (ht : Injective T) (ft : ∀ i, T i ≠ i) :
      ∃ k, ∀ i, T (e i) = e (der k i) := by
    obtain ⟨k,h⟩ := derangements (fun i ↦ e.symm (T (e i)))
      (e.symm.injective.comp (ht.comp e.injective))
      (fun i same ↦ ft (e i) (e.symm_apply_eq.mp same))
    exact ⟨k,fun i ↦ e.symm_apply_eq.mp (congrFun h i)⟩
  obtain ⟨u,x⟩ := number U hu fu
  obtain ⟨v,y⟩ := number V hv fv
  have pairs (i j) (ne : i ≠ j) : der u i = j ∨ der v i = j ∨ der u j = i ∨ der v j = i := by
    have h := cover _ _ (e.injective.ne ne)
    simpa only [x,y,e.injective.eq_iff] using h
  obtain ⟨inj,k,g⟩ := check u v pairs
  let p := Equiv.ofBijective (order (der u) (der v))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun {_ _} h ↦ inj _ _ h,rfl⟩)
  let s := p.trans e
  refine ⟨s,?_⟩
  have same : (fun i ↦ (s.symm (U (s i)),s.symm (V (s i)))) = forms k := by
    funext i
    apply Prod.ext
    · exact s.symm_apply_eq.mpr ((x (p i)).trans (congrArg e (g i).1))
    exact s.symm_apply_eq.mpr ((y (p i)).trans (congrArg e (g i).2))
  rw [same]
  exact canonicalForm k

variable {X : Type*} {M : code.Rep X}

/-- Each low row is numbered by its first high target. -/
theorem normalizedFour (h : ¬ Interleaving M 3) (l : ¬ Interleaving M 4)
    [Fintype (Index M 3)] [Fintype (Index M 4)]
    (high : Fintype.card (Index M 3) = 4) (low : Fintype.card (Index M 4) = 4) :
    ∃ (s : Fin 4 ≃ Index M 3) (t : Fin 4 ≃ Index M 4),
      (∀ i, aim (.inl rfl) (.inl rfl) (pick (t i)) = s i) ∧
      Canonical (fun i ↦ (s.symm (aim (.inl rfl) (.inl rfl) (pick (s i))),
        s.symm (aim (.inl rfl) (.inr rfl) (pick (s i))))) := by
  have free {a : ℕ} (r : Red a) (i : Index M 3) : aim (.inl rfl) r (pick i) ≠ i :=
    fun same ↦ (virtualEdge (.inl rfl) h r i same (.inl rfl) h r).1 rfl
  obtain ⟨s,canonical⟩ := normalize high _ _
    (injects (.inl rfl) h (.inl rfl) (.inl rfl))
    (injects (.inl rfl) h (.inl rfl) (.inr rfl))
    (free (.inl rfl)) (free (.inr rfl)) (pair (.inl rfl) h)
  let f : Index M 4 ≃ Index M 3 := Equiv.ofBijective _
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨injects (.inr rfl) l (.inl rfl) (.inl rfl),low.trans high.symm⟩)
  exact ⟨s,s.trans f.symm,fun i ↦ f.apply_symm_apply (s i),canonical⟩

end RACatalog.S0N2.RA79.UnsignedEnd
