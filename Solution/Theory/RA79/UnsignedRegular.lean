/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndGridConflict
public import Solution.Theory.RA79.EndPentagon
public import Solution.Theory.RA79.UnsignedPaint

/-! # The pentagon obstruction when the mixed targets are distinct -/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Deletion PageCover PageCover.Probe PageCover.Probe.Domain
open EndColumn (Grid atPoint paint values returnColumn triangle)
noncomputable section
variable {X : Type*} {M : code.Rep X} {a b : ℕ}

private def Regular [Finite (Index M 3)] [Finite (Index M 4)] (p : Probe M) :=
  Separate (.inl rfl) p ∧ Separate (.inr rfl) p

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
    (hs : ∀ i, Regular (pick (s i))) (lt : ∀ i, Regular (pick (t i)))
    (one : ∀ i, aim (.inl rfl) r (pick (s i)) = s (i + 1))
    (two : ∀ i, aim (.inl rfl) (rr r) (pick (s i)) = s (i + 2))
    (three : ∀ i, aim (.inl rfl) r (pick (t i)) = s (i + 1)) (x y : X) :
    ∃ g : Grid, g.R 10 11 = MissedTable.orient a 3 (M.L x y) ∧
      g.slot 10 false false = s.symm (aim (.inl rfl) r (atPoint M x)) ∧
      g.slot 11 false false = s.symm (aim (.inl rfl) r (atPoint M y)) := by
  obtain ⟨P,H,L,e,f⟩ := rows s t x y
  let R (i j : ℕ) := paint a (P i) (P j)
  let slot (i : ℕ) (low neg : Bool) :=
    slots r s t (P i) low neg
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
  have reg (i : ℕ) (small : i < 10) : Regular (P i) := by
    by_cases u : i < 5
    · rw [H ⟨i,u⟩]
      exact hs _
    let j : Fin 5 := ⟨i - 5,by omega⟩
    have e : P i = pick (t j) := (congrArg P (show i = 5 + j.val by dsimp [j]; omega)).trans (L j)
    rw [e]
    exact lt _
  have mark (i : ℕ) (low neg : Bool) (j : Fin 5) :
      (R i ((if low then 5 else 0) + j.val) = (if neg then 2 else 1) → slot i low neg = j) ∧
      (slot i low neg = j → holds 6 (R i ((if low then 5 else 0) + j.val))) ∧
      (i < 10 → slot i low neg = j →
        R i ((if low then 5 else 0) + j.val) = (if neg then 2 else 1)) := by
    unfold R
    cases low
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, H]
      have w := marked (.inl rfl) h r s (P i) neg j
      exact ⟨w.1,w.2.1,fun m ↦ w.2.2 (reg i m).1⟩
    simp only [↓reduceIte, L]
    have w := marked (.inr rfl) l r t (P i) neg j
    exact ⟨w.1,w.2.1,fun m ↦ w.2.2 (reg i m).2⟩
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
  refine ⟨⟨R,slot,hi,lo,(fun i low neg j m ↦
      ⟨(mark i low neg j).1,(mark i low neg j).2.2 m⟩),
    (fun i low neg j ↦ ⟨(mark i low neg j).1,(mark i low neg j).2.1⟩),
    first,second,third,sep,fun i j k ↦ triangle r _ _ _,ret⟩,?_,?_,?_⟩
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

/-- The first high target colours all points. Rotating both numberings moves
the first point of each test to zero, so that the pentagon obstruction applies. -/
theorem noRegular [Nonempty X] (h : ¬ Interleaving M 3) (l : ¬ Interleaving M 4)
    [Fintype (Index M 3)] [Fintype (Index M 4)]
    (high : Fintype.card (Index M 3) = 5) (low : Fintype.card (Index M 4) = 5)
    (lh : ∀ i : Index M 4, aim (b := 3) (.inl rfl) (.inl rfl) (pick i) ≠
      aim (b := 3) (.inl rfl) (.inr rfl) (pick i))
    (hl : ∀ i : Index M 3, aim (b := 4) (.inr rfl) (.inl rfl) (pick i) ≠
      aim (b := 4) (.inr rfl) (.inr rfl) (pick i)) : False := by
  obtain ⟨a,r,s,t,one,two,three,four⟩ := numbered h l high low
  let k (x : X) := s.symm (aim (.inl rfl) r (atPoint M x))
  refine EndColumn.pentagon (M := M) r k ?_ (fun x y ↦ ?_) Grid.forbidden
  · intro x y red eq
    obtain ⟨_,g⟩ := (labels (atPoint M x) (atPoint M y)).exists
    obtain ⟨_,e⟩ := g.exists
    exact distinct (.inl rfl) r (e ▸ red) (s.symm.injective eq)
  let u := (Equiv.addRight (k x)).trans s
  let v := (Equiv.addRight (k x)).trans t
  have shift (i j : Fin 5) : u (i + j) = s (i + k x + j) :=
    congrArg s (add_right_comm i j (k x))
  obtain ⟨g,e,f,w⟩ := assemble h l r u v
    (fun i ↦ ⟨oppositeNe (.inl rfl) h high (u i),hl _⟩)
    (fun i ↦ ⟨lh (v i),four (i + k x)⟩)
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
end RACatalog.S0N2.RA79.UnsignedEnd
