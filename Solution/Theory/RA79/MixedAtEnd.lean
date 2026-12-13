/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FirstColumn

/-! # Asymmetric contacts of opposite directions, with one extreme side -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion PageCover
variable {X : Type*} {M : code.Rep X} {A B C D : X → Prop} {b c : ℕ}

/-- The sample is taken from a fixed set P on which every old blue
comparison into the new sample has label b. -/
def ChainFrom (M : code.Rep X) (A B : X → Prop) (b : ℕ) :=
  ∃ P : X → Prop, Samples M A B (fun F z ↦ P z ∧
    ∀ t ∈ F, P t → Red (M.L t z) ∨ M.L t z = b)

theorem PageCover.EndFrom.chain (h : EndFrom M A B b) : ChainFrom M A B b := by
  refine ⟨fun _ ↦ True,fun F ↦ ?_⟩
  obtain ⟨x,o,u,t,e⟩ := h F
  exact ⟨x,o,u,t,trivial,fun z m _ ↦ e z m⟩

theorem FirstColumn.chain {f} (h : FirstColumn M A B f b) (u : ∀ z, B z → C z) :
    ChainFrom M A C b := by
  refine ⟨fun z ↦ f z = b,fun F ↦ ?_⟩
  obtain ⟨x,o,v,t,e,k⟩ := h F
  exact ⟨x,o,u _ v,t,e,fun z m p ↦ .inr ((k z m).trans p)⟩

/-- An asymmetric pair with the second side extreme and the first
side sampled in the opposite blue direction. -/
def MixedAtEnd (M : code.Rep X) :=
  ∃ (A B : X → Prop) (b : ℕ), Blue b ∧
    ChainFrom M A B (7 - b) ∧ EndFrom M B (fun z ↦ ¬ A z) b

theorem MixedAtEnd.mixed (h : MixedAtEnd M) : MixedHalf M := by
  obtain ⟨A,B,b,k,⟨_,u⟩,v⟩ := h
  obtain ⟨_,v⟩ := v.chain
  obtain ⟨x,y,a,l,i,j,F,G,o,t,s⟩ := u.asymmetric v
  have f := (t 1).1.2 _ (s 0 1 (by decide)).1.1 (t 0).1.1
  have g := (t 1).2.2 _ (s 0 1 (by decide)).2.2 (t 0).2.1
  rw [(o.chains 0 1 (by decide)).1] at f
  rw [(o.chains 0 1 (by decide)).2] at g
  have := o.first
  have := o.second
  unfold Red at f g
  exact ⟨x,y,a,l,i,j,o,by omega⟩

end RACatalog.S0N2.RA79
