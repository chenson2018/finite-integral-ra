/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SingleParts
public import Solution.Theory.RA79.SingleSink

/-! # One side of a signed cut is regular -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

variable {A B : X → Prop} {u v h t : X}

include k cov cut ind apart disj wy hz lx

/-- A violation in the lower block gives every recurrent upper point
a contact with a lower singleton and hence a successor in the upper block. -/
theorem oneRegular (six : ExactPalette M 6) (r : Red d)
    (a : SignedCover M L H W b (3 - d) A) (c : SignedCover M H L W (7 - b) d B) :
    RegularSide M L W (7 - b) B ∨ RegularSide M H W b A := by
  classical
  by_cases reg : RegularSide M L W (7 - b) B
  · exact .inl reg
  right
  unfold RegularSide at reg
  push Not at reg
  obtain ⟨u,hu,bu,v,_,bv,e,re,uv,miss⟩ := reg
  rw [bd k] at miss
  obtain ⟨s,ws,rule⟩ := missingAbove k cov cut ind apart disj wy hz hu.1 (rr re) miss
  intro i hi ai j _ aj f rf ij
  obtain ⟨w,ww,top,iw,_⟩ := hi.2 {s}
  obtain ⟨p,up,wp⟩ := bracket M (rr re) k
    (show u ≠ w from fun eq ↦ apart u hu.1 (eq.symm ▸ ww))
  have lp := rule w ww ((top s (by simp)).resolve_left (ind _ _ ws ww)) p up wp
  have sp := c.sign p lp fun bp ↦ BlockPath c.block (rr re) (rev re uv) up bv bu bp
  have edge : Red (M.L p i) := reverseRed M
    (by_contra fun n ↦ cut i p hi.1 lp (step M k iw wp n))
  have ret := (upperIff k cov cut ind apart disj wy hz lp hi.1 edge).mp hi.2
  have pi := sp.eq r edge (by rwa [bd k])
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (u v) (m : L u) (g : H v) (o : M.L u v = 7 - b) :=
    cut v u g m ((flip M (br k) o).trans (bd k))
  have si := singleContact (br k) swap rc ind disj apart wy lx hz six r sp hi.1 pi
  rw [bd k] at si
  obtain ⟨q,_,aq,iq⟩ := singleSource k cov cut ind apart disj wy hz lx six r a sp hi.1 pi
  have fd : f = d := by
    by_contra ne
    have eq : 3 - f = d := by unfold Red at rf r; omega
    exact BlockPath a.block r ((rev rf ij).trans eq) iq aj ai aq
  rw [fd]
  exact si.2.2.1

end RACatalog.S0N2.RA79.IndependentCut
