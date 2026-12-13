/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Infinite
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Data.Finset.Range

/-!
# The directions across an infinite red biclique of 79₈₃

Thin both sides to blue chains. The cross edges have constant direction,
or their directions encode the order on ℕ. In the second case, every
rich set and every red neighbourhood meets some side only finitely.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X)

def BlueChain (x : ℕ → X) :=
  ∃ b, (b = 3 ∨ b = 4) ∧ ∀ i j, i < j → M.L (x i) (x j) = b

def Uniform :=
  ∃ (x y : ℕ → X) (a : ℕ), BlueChain M x ∧ BlueChain M y ∧ Red a ∧
    ∀ i j, M.L (x i) (y j) = a

structure Staircase (x y : ℕ → X) (a : ℕ) : Prop where
  left : BlueChain M x
  right : BlueChain M y
  red : Red a
  earlier : ∀ i j, i ≤ j → M.L (x i) (y j) = a
  later : ∀ i j, j < i → M.L (y j) (x i) = a

private theorem monoBlue (x : ℕ → X) (inj : Function.Injective x) (b : Fin 5)
    (eq : ∀ i j, i < j → M.L (x i) (x j) = b.val) : b.val = 3 ∨ b.val = 4 := by
  have nz : b.val ≠ 0 := fun e ↦ (by decide : (0 : ℕ) ≠ 1)
    (inj ((M.eq_zero_iff _ _).mp ((eq 0 1 (by decide)).trans e)))
  have nr : ¬ Red b.val := by
    intro r
    exact comparable M r (eq 0 1 (by decide)) (eq 0 2 (by decide))
      (by rw [eq 1 2 (by decide)]; exact r)
  unfold Red at nr
  omega

/-- Every infinite subset contains a blue chain in one of the two
orientations. -/
theorem chainIn {S : Set X} (s : S.Infinite) : ∃ x, BlueChain M x ∧ ∀ i, x i ∈ S := by
  let u := s.natEmbedding S
  obtain ⟨g,b,inc,same⟩ := thin fun i j ↦ (⟨M.L (u i) (u j),M.lt _ _⟩ : Fin 5)
  let x (i) := (u (g i)).val
  have eq (i j) (h : i < j) : M.L (x i) (x j) = b.val := congrArg Fin.val (same i j h)
  exact ⟨x,⟨_,monoBlue M x (fun _ _ h ↦ inc.injective (u.injective (Subtype.ext h))) b eq,eq⟩,
    fun i ↦ (u (g i)).property⟩

theorem directions (bic : Biclique M) :
    Uniform M ∨ ∃ x y a, Staircase M x y a := by
  classical
  obtain ⟨S,T,s,t,red⟩ := bic
  let u := s.natEmbedding S
  let v := t.natEmbedding T
  let e (p q : X) : Fin 5 := ⟨M.L p q,M.lt _ _⟩
  obtain ⟨g,⟨b,c,a,d⟩,inc,same⟩ := thin fun i j ↦
    (e (u i) (u j), e (v i) (v j), e (u i) (v j), e (v i) (u j))
  let U (i) := (u (g i)).val
  let V (i) := (v (g i)).val
  have uu (i j) (h : i < j) : M.L (U i) (U j) = b.val :=
    congrArg (fun z ↦ z.1.val) (same i j h)
  have vv (i j) (h : i < j) : M.L (V i) (V j) = c.val :=
    congrArg (fun z ↦ z.2.1.val) (same i j h)
  have uv (i j) (h : i < j) : M.L (U i) (V j) = a.val :=
    congrArg (fun z ↦ z.2.2.1.val) (same i j h)
  have vu (i j) (h : i < j) : M.L (V i) (U j) = d.val :=
    congrArg (fun z ↦ z.2.2.2.val) (same i j h)
  have ra : Red a.val := by
    rw [← uv 0 1 (by decide)]
    exact red _ (u _).property _ (v _).property
  let x (i) := U (2*i)
  let y (i) := V (2*i+1)
  have bx : BlueChain M x :=
    ⟨_,monoBlue M U (fun _ _ h ↦ inc.injective (u.injective (Subtype.ext h))) b uu,
      fun i j h ↦ uu _ _ (by omega)⟩
  have by' : BlueChain M y :=
    ⟨_,monoBlue M V (fun _ _ h ↦ inc.injective (v.injective (Subtype.ext h))) c vv,
      fun i j h ↦ vv _ _ (by omega)⟩
  have early (i j) (h : i ≤ j) : M.L (x i) (y j) = a.val := uv _ _ (by omega)
  have late (i j) (h : j < i) : M.L (y j) (x i) = d.val := vu _ _ (by omega)
  by_cases ad : d.val = a.val
  · exact .inr ⟨x,y,_,bx,by',ra,early,fun i j h ↦ (late i j h).trans ad⟩
  left
  refine ⟨x,y,_,bx,by',ra,fun i j ↦ ?_⟩
  rcases le_or_gt i j with h | h
  · exact early i j h
  have r : Red (M.L (x i) (y j)) := red _ (u _).property _ (v _).property
  have rev := M.L_conv sound.lawful (x i) (y j)
  rw [late i j h] at rev
  rcases r with p | p <;> rw [p] at rev ⊢
  · change d.val = 2 at rev
    unfold Red at ra
    omega
  · change d.val = 1 at rev
    unfold Red at ra
    omega

private theorem noPath {P : X → Prop} (p : Block M P) {u v w : X} {a : ℕ}
    (hu : P u) (hv : P v) (hw : P w) (ra : Red a)
    (uv : M.L u v = a) (vw : M.L v w = a) : False := by
  obtain ⟨b,rb,miss⟩ := p v hv
  have vu := miss u hu
  rw [M.L_conv sound.lawful u v,uv] at vu
  have ne : a ≠ b := fun e ↦ miss w hw (vw.trans e)
  rcases ra with rfl | rfl <;> rcases rb with rfl | rfl <;> contradiction

namespace Staircase

variable {M} {x y : ℕ → X} {a : ℕ} (s : Staircase M x y a)
include s

/-- Within a block the index sets of the two sides cannot interleave. -/
theorem separated {P : X → Prop} (p : Block M P) :
    (∀ i j, P (x i) → P (y j) → i ≤ j) ∨
    (∀ i j, P (x i) → P (y j) → j < i) := by
  by_contra! h
  obtain ⟨⟨i,j,xi,yj,ji⟩,k,l,xk,yl,kl⟩ := h
  rcases le_or_gt k j with kj | jk
  · exact noPath M p xk yj xi s.red (s.earlier _ _ kj) (s.later _ _ ji)
  · exact noPath M p yj xk yl s.red (s.later _ _ jk) (s.earlier _ _ kl)

theorem finiteSide {P : X → Prop} (p : Block M P) :
    Set.Finite {i | P (x i)} ∨ Set.Finite {j | P (y j)} := by
  rcases s.separated p with f | g
  · by_cases e : ∃ j, P (y j)
    · obtain ⟨j,hj⟩ := e
      exact .inl ((Finset.range (j+1)).finite_toSet.subset (fun i hi ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (f i j hi hj))))
    · exact .inr (Set.finite_empty.subset fun j hj ↦ (e ⟨j,hj⟩).elim)
  · by_cases e : ∃ i, P (x i)
    · obtain ⟨i,hi⟩ := e
      exact .inr ((Finset.range i).finite_toSet.subset (fun j hj ↦
        Finset.mem_range.mpr (g i j hi hj)))
    · exact .inl (Set.finite_empty.subset fun i hi ↦ (e ⟨i,hi⟩).elim)

theorem diagonal {P : X → Prop} (p : Block M P) {i j}
    (u : P (x i) ∧ P (y i)) (v : P (x j) ∧ P (y j)) : i = j := by
  rcases s.separated p with f | g
  · exact le_antisymm (f i j u.1 v.2) (f j i v.1 u.2)
  · exact (lt_irrefl i (g i i u.1 u.2)).elim

theorem uniqueIndex {i j} {z : X} (u : Page M (x i) (y i) z)
    (v : Page M (x j) (y j) z) : i = j :=
  s.diagonal (P := fun t ↦ Red (M.L t z))
    (limitBlock M (f := Filter.atTop (α := ℕ)) (fun _ ↦ z)
      (fun _ h ↦ Filter.Eventually.of_forall fun _ ↦ h)) u v

end Staircase

theorem catalogDirections {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    Uniform R ∨ ∃ x y a, Staircase R x y a :=
  directions _ (catalogInfiniteBiclique sat root)

end RACatalog.S0N2.RA79
