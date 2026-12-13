/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ActiveFull

/-! # Independent centres from paired blocks -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)


include k cov cut ind apart disj wy hz lx

/-- If every upper complement can be put in a block
with full lower complement, a red edge between
two centres would give two opposite families of blue midpoints.
Use one family to build the cover, then use the other to complete
a directed red path inside the opposite block. -/
theorem independentOfPairing
    (lower : ∀ A, Active M L H W b A →
      ∃ B, Active M H L W (7 - b) B ∧ (∀ i, H i → ¬ A i → B i) ∧
        ∀ q, L q → ¬ B q → Both M L W b q) : Independent M (Both M L W b) := by
  classical
  intro u v a c r
  let P := fun q ↦ M.L v q = b ∧ M.L q u = b
  have chooseBelow (F : Finset X) : OftenBetween M L W b fun q ↦
      ¬ Both M L W b q ∧ P q ∧ ∀ j ∈ F, False → M.L q j = b := by
    intro G
    obtain ⟨q,m,qu,e⟩ := splitSign k ind apart r (a _ r) {v} G
    have vq := (e v (by simp) c).1 rfl
    exact ⟨q,m,fun t ↦ rb (reverseRed M r) k (bothTrans k ind apart c t a vq qu),
      ⟨vq,qu⟩,fun _ _ n ↦ n.elim⟩
  obtain ⟨A,g,_,late⟩ := activeOf k cov cut ind apart disj wy hz lx
    (I := fun _ ↦ False) (P := P) chooseBelow
  obtain ⟨i,h,n⟩ := g.nonempty k cov cut ind disj wy hz
  obtain ⟨B,f,inc,full⟩ := lower A g
  have put (q) (l : L q) (bad : ¬ Both M L W b q) : B q :=
    by_contra fun out ↦ bad (full q l out)
  obtain ⟨q,m,bad,⟨vq,qu⟩,qi⟩ := late i h n ∅
  have ret := (upperIff k cov cut ind apart disj wy hz m.1 h qi).mp (g.core i h n)
  obtain ⟨G,miss⟩ := avoidSign k ind apart qi ret
  have s := reverseRed M r
  obtain ⟨p,l,pv,e⟩ := splitSign k ind apart s (c _ s) {u} G
  have up := (e u (by simp) a).1 rfl
  have bp := put p l.1 fun t ↦ rb r k (bothTrans k ind apart a t c up pv)
  have qp := diagonal M k qu up pv vq
  have pq : M.L p q = M.L q i := by
    have := miss p l
    have := rev qp rfl
    unfold Red at qi qp
    omega
  exact BlockPath f.block qi pq rfl bp (put q m.1 bad) (inc i h n)

end RACatalog.S0N2.RA79.IndependentCut
