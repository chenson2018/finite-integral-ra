/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndGrid
public import Solution.Theory.RA79.EndNumbering
public import Solution.Theory.RA79.EndReturnColumn

/-! # Realizing the grid tests on any pair of points -/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndColumn
open Deletion PageCover PageCover.Probe PageCover.Probe.Domain
noncomputable section
variable {X : Type*} {M : code.Rep X} {a b : ℕ}

private theorem paintedRed (r : Red a) (p q : Probe M) :
    holds 6 (paint a p q) ↔ Red (p.L q) := by
  have law : ∀ i : Fin 5, holds 6 (MissedTable.orient a 3 i) ↔ Red i.val := by
    rcases r with rfl|rfl <;> unfold Red <;> decide +kernel
  exact law (existsLabel p q).choose

private def aim (k : Blue b) (r : Red a) [Finite (Index M b)]
    (s : Fin 5 ≃ Index M b) (p : Probe M) (neg : Bool) : Fin 5 :=
  if neg then s.symm (target k (rr r) p) else s.symm (target k r p)

private theorem marked (k : Blue b) (n : ¬ Interleaving M b) (r : Red a)
    [Finite (Index M b)] (s : Fin 5 ≃ Index M b) (p : Probe M) (neg : Bool) (j : Fin 5) :
    paint a p (pick (s j)) = (if neg then 2 else 1) ↔ aim k r s p neg = j := by
  have law : ∀ i : Fin 5, (MissedTable.orient a 3 i = 1 ↔ i.val = a) ∧
      (MissedTable.orient a 3 i = 2 ↔ i.val = 3 - a) := by
    rcases r with rfl|rfl <;> decide +kernel
  have e := law (existsLabel p (pick (s j))).choose
  cases neg
  · exact e.1.trans ((hit k n r p _).trans s.symm_apply_eq.symm)
  exact e.2.trans ((hit k n (rr r) p _).trans s.symm_apply_eq.symm)

/-- Use two rows for the given points after the two sets of five columns. -/
private theorem rows (s : Fin 5 ≃ Index M 3) (t : Fin 5 ≃ Index M 4) (x y : X) :
    ∃ P : ℕ → Probe M, (∀ i : Fin 5, P i.val = pick (s i)) ∧
      (∀ i : Fin 5, P (5 + i.val) = pick (t i)) ∧ P 10 = atPoint M x ∧ P 11 = atPoint M y := by
  refine ⟨fun i ↦ if u : i < 5 then pick (s ⟨i,u⟩)
    else if v : i < 10 then pick (t ⟨i - 5,by omega⟩)
    else if i = 10 then atPoint M x else atPoint M y,?_,?_,rfl,rfl⟩
  · intro i
    exact dite_eq_left i.isLt
  intro i
  dsimp only
  rw [dite_eq_right (by omega),dite_eq_left (by omega)]
  congr 2
  exact Fin.ext (by simp)

private theorem assemble (h : ¬ Interleaving M 3) (l : ¬ Interleaving M 4)
    [Finite (Index M 3)] [Finite (Index M 4)]
    (r : Red a) (s : Fin 5 ≃ Index M 3) (t : Fin 5 ≃ Index M 4)
    (one : ∀ i, target (.inl rfl) r (pick (s i)) = s (i + 1))
    (two : ∀ i, target (.inl rfl) (rr r) (pick (s i)) = s (i + 2))
    (three : ∀ i, target (.inl rfl) r (pick (t i)) = s (i + 1)) (x y : X) :
    ∃ g : Grid, g.R 10 11 = MissedTable.orient a 3 (M.L x y) ∧
      g.slot 10 false false = s.symm (target (.inl rfl) r (atPoint M x)) ∧
      g.slot 11 false false = s.symm (target (.inl rfl) r (atPoint M y)) := by
  obtain ⟨P,H,L,e,f⟩ := rows s t x y
  let R (i j : ℕ) := paint a (P i) (P j)
  let slot (i : ℕ) (low neg : Bool) :=
    if low then aim (.inr rfl) r t (P i) neg else aim (.inl rfl) r s (P i) neg
  have hi (i : ℕ) (j : Fin 5) : holds 14 (R i j.val) := by
    unfold R
    rw [H]
    rcases values (far (s j)) (P i) with z|z
    · exact widen 14 ((paintedRed r _ _).mpr z) (by decide +kernel)
    unfold paint
    rw [z]
    rcases r with rfl|rfl <;> decide +kernel
  have lo (i : ℕ) (j : Fin 5) : holds 22 (R i (5 + j.val)) := by
    unfold R
    rw [L]
    rcases values (far (t j)) (P i) with z|z
    · exact widen 22 ((paintedRed r _ _).mpr z) (by decide +kernel)
    unfold paint
    rw [z]
    rcases r with rfl|rfl <;> decide +kernel
  have mark (i : ℕ) (low neg : Bool) (j : Fin 5) :
      R i ((if low then 5 else 0) + j.val) = (if neg then 2 else 1) ↔ slot i low neg = j := by
    cases low
    · change paint a (P i) (P (0 + j.val)) = _ ↔ _
      rw [zero_add,H]
      exact marked (.inl rfl) h r s (P i) neg j
    change paint a (P i) (P (5 + j.val)) = _ ↔ _
    rw [L]
    exact marked (.inr rfl) l r t (P i) neg j
  have first (i : Fin 5) : slot i.val false false = i + 1 := by
    unfold slot
    rw [H]
    exact s.symm_apply_eq.mpr (one i)
  have second (i : Fin 5) : slot i.val false true = i + 2 := by
    unfold slot
    rw [H]
    exact s.symm_apply_eq.mpr (two i)
  have third (i : Fin 5) : slot (5 + i.val) false false = i + 1 := by
    unfold slot
    rw [L]
    exact s.symm_apply_eq.mpr (three i)
  have sep (i j : Fin 5) (ne : i ≠ j) :
      holds 6 (R (5 + i.val) (5 + j.val)) ∨ holds 6 (R (5 + j.val) (5 + i.val)) := by
    unfold R
    rw [L,L,paintedRed r,paintedRed r]
    exact covers (.inr rfl) l (t.injective.ne ne)
  have ret (i j : Fin 5) (red : holds 6 (R (5 + j.val) i.val)) :
      ∃ A : ℕ → Fin 5, (∀ u, holds 30 (A u)) ∧
        (∀ u, tri5 (R u i.val) 3 (A u) = true) ∧
        (∀ u, tri5 (A u) 3 (R u (5 + j.val)) = true) ∧
        (∀ u v, tri5 (R u v) (A v) (A u) = true) := by
    unfold R at *
    rw [H,L,paintedRed r] at red
    rw [H,L]
    obtain ⟨A,n,b,c,d⟩ := returnColumn r _ _ (far (s i)) (far (t j)) (.inr red)
    have nz : ∀ x : Fin 5, x ≠ 0 → holds 30 x := by decide +kernel
    exact ⟨fun u ↦ A (P u),fun u ↦ nz _ (n _),fun u ↦ b _,fun u ↦ c _,fun u v ↦ d _ _⟩
  refine ⟨⟨R,slot,hi,lo,(fun i low neg j _ ↦ mark i low neg j),
    (fun i low neg j ↦ ⟨(mark i low neg j).mp,fun e ↦ by
      rw [(mark i low neg j).mpr e]
      cases neg <;> decide⟩),first,second,third,sep,fun i j k ↦ triangle r _ _ _,ret⟩,
    ?_,?_,?_⟩
  · change paint a (P 10) (P 11) = _
    rw [e,f]
    obtain ⟨_,g⟩ := (labels (atPoint M x) (atPoint M y)).exists
    obtain ⟨_,u⟩ := g.exists
    exact congrArg (MissedTable.orient a 3) u.symm
  · change slot 10 false false = _
    unfold slot
    rw [e]
    rfl
  change slot 11 false false = _
  unfold slot
  rw [f]
  rfl

/-- Colour the entire representation by the first high target. For a test on
x and y, start the numbering of both ends at the colour of x. -/
theorem realize (h : ¬ Interleaving M 3) (l : ¬ Interleaving M 4) [Nonempty X] :
    ∃ (a : ℕ) (_ : Red a) (k : X → Fin 5),
      (∀ x y, Red (M.L x y) → k x ≠ k y) ∧
      ∀ x y : X, ∃ g : Grid, g.R 10 11 = MissedTable.orient a 3 (M.L x y) ∧
        g.slot 10 false false = 0 ∧ g.slot 11 false false = k y - k x := by
  let := finite (.inl rfl) h
  let := finite (.inr rfl) l
  let := Fintype.ofFinite (Index M 3)
  let := Fintype.ofFinite (Index M 4)
  obtain ⟨a,r,s,t,one,two,three⟩ := numbered h l
  let k (x : X) := s.symm (target (.inl rfl) r (atPoint M x))
  refine ⟨a,r,k,?_,fun x y ↦ ?_⟩
  · intro x y red eq
    have same := s.symm.injective eq
    have u := targetLabel (.inl rfl) r (atPoint M x)
    rw [same] at u
    obtain ⟨_,g⟩ := (labels (atPoint M x) (atPoint M y)).exists
    obtain ⟨_,e⟩ := g.exists
    exact distinct (e ▸ red) r u (targetLabel (.inl rfl) r (atPoint M y))
  let u := (Equiv.addRight (k x)).trans s
  let v := (Equiv.addRight (k x)).trans t
  have shift (i j : Fin 5) : u (i + j) = s (i + k x + j) :=
    congrArg s (add_right_comm i j (k x))
  obtain ⟨g,e,f,w⟩ := assemble h l r u v
    (fun i ↦ (one (i + k x)).trans (shift i 1).symm)
    (fun i ↦ (two (i + k x)).trans (shift i 2).symm)
    (fun i ↦ (three (i + k x)).trans (shift i 1).symm) x y
  refine ⟨g,e,f.trans ?_,w.trans ?_⟩
  · apply u.symm_apply_eq.mpr
    change _ = s (0 + k x)
    rw [zero_add]
    exact (s.apply_symm_apply _).symm
  apply u.symm_apply_eq.mpr
  change _ = s (k y - k x + k x)
  rw [sub_add_cancel]
  exact (s.apply_symm_apply _).symm

end
end RACatalog.S0N2.RA79.EndColumn
