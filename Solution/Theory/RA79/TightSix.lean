/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SixPointTest
public import Solution.Theory.RA79.ReturnMatching

/-!
# Equality in the six-point test

If there are twelve high supports, each support occurs exactly once
in any six-point test. Even when we restrict the first point to a
large set of some probe, we can force that occurrence to miss both
auxiliary blocks.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal Filter
variable {X : Type*} {M : code.Rep X} {b : ℕ}

section
variable [Fintype (Index M b)] (k : Blue b) (no : ¬ FixedAnchor M b)
  (n : Fintype.card (Index M b) = 12)

include k no in
open Classical in
theorem countSupports (x : X) :
    (∑ i : Index M b, if i.val x then 1 else 0) ≤ 2 := by
  have t := fixedAtMostTwo k no (fun i : Index M b ↦ far i)
    (fun _ _ e ↦ UnsignedEnd.ext e) x
  simpa only [Finset.sum_boole,Nat.cast_id,picked] using t

include k no n in
theorem tightSample {A B : Index M b → X → Prop}
    (a : ∀ i, Block M (A i)) (d : ∀ i, Block M (B i))
    (cov : ∀ i x, i.val x ∨ A i x ∨ B i x)
    {p : Probe M} (fresh : p.Fresh) {P : X → Prop} (many : ∀ᶠ i in U X, P (p.val i)) :
    ∃ x y t l w r s, P x ∧ P y ∧
      M.L y r = 1 ∧ M.L x l = 1 ∧ M.L y t = 1 ∧
      M.L r l = 1 ∧ M.L l t = 1 ∧ M.L t w = 1 ∧ M.L w s = 1 ∧
      M.L t x = 1 ∧ M.L w y = 1 ∧ M.L s x = 1 ∧
      ∀ i : Index M b, (A i x → ¬ i.val x) ∧
        ((i.val r ∨ i.val l) → (i.val w ∨ i.val s) → False) := by
  classical
  obtain ⟨x,y,t,l,w,r,s,px,py,yr,xl,yt,rl,lt,tw,ws,tx,wy,sx,test⟩ :=
    markedSix a d fresh many
  refine ⟨x,y,t,l,w,r,s,px,py,yr,xl,yt,rl,lt,tw,ws,tx,wy,sx,fun i ↦ ?_⟩
  let f (i : Index M b) :=
    (if i.val x then 1 else 0) + (if i.val t then 1 else 0) +
    (if i.val l then 1 else 0) + (if i.val w then 1 else 0) +
    (if i.val r then 1 else 0) + (if i.val s then 1 else 0)
  have seen (j : Index M b) :
      (j.val x ∧ ¬ A j x) ∨ j.val t ∨ j.val l ∨ j.val w ∨ j.val r ∨ j.val s := by
    obtain ⟨z,m,u,v⟩ := test j
    have h := (cov j z).resolve_right fun e ↦ e.elim u v
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> tauto
  have upper : ∑ j, f j ≤ 12 := by
    simp only [f,Finset.sum_add_distrib]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (countSupports k no x) (countSupports k no t))
      (countSupports k no l)) (countSupports k no w)) (countSupports k no r))
      (countSupports k no s)
  have le : f i ≤ 1 := by
    by_contra! bad
    have u : (∑ _j : Index M b, 1) < ∑ j, f j := by
      refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,bad⟩
      intro j _
      have := seen j
      unfold f
      grind only
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,n] at u
    omega
  have := seen i
  unfold f at le
  grind only

end
end RACatalog.S0N2.RA79.UnsignedEnd
