/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FullOutside

/-! # Classes used to share colours across the cut -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

variable {A B : X → Prop} {u v h t : X}

/-- An internal edge off the distinguished class forces the
opposite sign to return at any recurrent endpoint. -/
def RegularSide (M : code.Rep X) (H W : X → Prop) (b : ℕ) (A : X → Prop) :=
  ∀ i, Core M H W b i → A i → ∀ j, H j → A j → ∀ e, Red e → M.L i j = e →
    Returns M H W (7 - b) (3 - e) i

/-- In H take the vertices having a successor within the block. -/
def HasNext (M : code.Rep X) (H A : X → Prop) (d : ℕ) (i : X) :=
  ∃ j, H j ∧ A j ∧ M.L i j = d

/-- In the lower remainder take the vertices with a predecessor. -/
def HasPrev (M : code.Rep X) (L W : X → Prop) (b d : ℕ) (p : X) :=
  ∃ q, Rest M L W (7 - b) d q ∧ M.L q p = d

def MeetsClass (M : code.Rep X) (H A : X → Prop) (p : X) :=
  ∃ i, H i ∧ ¬ A i ∧ Red (M.L i p)

def MeetsSingle (M : code.Rep X) (L W : X → Prop) (b d : ℕ) (i : X) :=
  ∃ p, Single M L W (7 - b) d p ∧ Red (M.L i p)

/-- Move the upper vertices that would clash with a lower singleton. -/
def Shift (M : code.Rep X) (L H W A : X → Prop) (b d : ℕ) (i : X) :=
  H i ∧ A i ∧ ¬ HasNext M H A d i ∧ MeetsSingle M L W b d i

end RACatalog.S0N2.RA79.IndependentCut
