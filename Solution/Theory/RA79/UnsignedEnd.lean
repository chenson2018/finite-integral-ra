/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndTargetMaps

/-! # Unsigned supports and the two signed targets at a blue end -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
namespace UnsignedEnd
noncomputable section
variable {X : Type*} {M : code.Rep X} {a b : ℕ}

variable {s t : Probe M}

/-- Two different supports at one end. Both orders of sampling across them are blue. -/
def Interleaving (M : code.Rep X) (b : ℕ) :=
  Blue b ∧ ∃ s t : Probe M, Far s b ∧ Far t b ∧ s.L t = b ∧ t.L s = b ∧ s.support ≠ t.support

theorem agree (k : Blue b) (n : ¬ Interleaving M b) (f : Far s b) (g : Far t b)
    (a : ¬ Red (s.L t)) (d : ¬ Red (t.L s)) : s.support = t.support :=
  by_contra fun ne ↦ n ⟨k,s,t,f,g,(EndColumn.values g s).resolve_left a,
    (EndColumn.values f t).resolve_left d,ne⟩

theorem unique (k : Blue b) (n : ¬ Interleaving M b) (f : Far s b) (g : Far t b)
    (p : Probe M) (r : Red a) (u : p.L s = a) (v : p.L t = a) : s.support = t.support := by
  have miss {x y : Probe M} (l : p.L x = a) (m : p.L y = a) : ¬ Red (x.L y) := by
    intro h
    have eq := (cycle (l.symm ▸ r) (m.symm ▸ r) h).1
    unfold Red at r
    omega
  exact agree k n f g (miss u v) (miss v u)

def Index (M : code.Rep X) (b : ℕ) :=
  {f : X → Prop // ∃ p : Probe M, Far p b ∧ p.support = f}

def pick (i : Index M b) : Probe M := i.property.choose

theorem far (i : Index M b) : Far (pick i) b := i.property.choose_spec.1

theorem picked (i : Index M b) : (pick i).support = i.val := i.property.choose_spec.2

theorem ext {i j : Index M b} (e : (pick i).support = (pick j).support) : i = j := by
  apply Subtype.ext
  exact (picked i).symm.trans (e.trans (picked j))

theorem covers (k : Blue b) (n : ¬ Interleaving M b) {i j : Index M b} (ne : i ≠ j) :
    Red ((pick i).L (pick j)) ∨ Red ((pick j).L (pick i)) := by
  by_contra! h
  exact ne (ext (agree k n (far i) (far j) h.1 h.2))

/-- Among six supports there would be at most twelve directed red pairs
and at least fifteen. Count both orientations and include the diagonal. -/
theorem noSix (k : Blue b) (n : ¬ Interleaving M b) (f : Fin 6 → Index M b)
    (inj : Function.Injective f) : False := by
  classical
  let S (i : Fin 6) (a : ℕ) :=
    Finset.univ.filter fun j : Fin 6 ↦ (pick (f i)).L (pick (f j)) = a
  have size (i : Fin 6) {a : ℕ} (r : Red a) : (S i a).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j h l g
    exact inj (ext (unique k n (far _) (far _) _ r
      (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp g).2))
  let A (i : Fin 6) := (S i 1 ∪ S i 2).image (fun j ↦ (i,j))
  let B := Finset.univ.biUnion A
  have bound : B.card ≤ 12 := by
    apply (Finset.card_biUnion_le_card_mul _ _ 2 ?_).trans (by decide)
    intro i _
    exact Finset.card_image_le.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (size i (.inl rfl)) (size i (.inr rfl))))
  let C := B.image Prod.swap
  let D := Finset.univ.image fun i : Fin 6 ↦ (i,i)
  have all : Finset.univ ⊆ B ∪ C ∪ D := by
    rintro ⟨i,j⟩ _
    have mem {s t : Fin 6} (r : Red ((pick (f s)).L (pick (f t)))) : (s,t) ∈ B := by
      apply Finset.mem_biUnion.mpr
      refine ⟨s,Finset.mem_univ _,Finset.mem_image_of_mem _ ?_⟩
      simpa [S,Red] using r
    by_cases h : i = j
    · subst j
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    apply Finset.mem_union_left
    rcases covers k n (show f i ≠ f j from fun e ↦ h (inj e)) with l|l
    · exact Finset.mem_union_left _ (mem l)
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.swap (mem l))
  have val := (Finset.card_le_card all).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add bound (Finset.card_image_le.trans bound))) Finset.card_image_le))
  simp at val

theorem finite (k : Blue b) (n : ¬ Interleaving M b) : Finite (Index M b) := by
  by_contra h
  let : Infinite (Index M b) := not_finite_iff_infinite.mp h
  exact noSix k n _ ((Infinite.natEmbedding _).injective.comp (Fin.val_injective (n := 6)))

theorem upper (k : Blue b) (n : ¬ Interleaving M b) [Fintype (Index M b)] :
    Fintype.card (Index M b) ≤ 5 := by
  by_contra! bad
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 6) ≤ Fintype.card (Index M b) by rw [Fintype.card_fin]; omega)
  exact noSix k n f f.injective

theorem extremeProbe (k : Blue b) (r : Red a) (x : X) :
    ∃ p : Probe M, Far p b ∧ EndColumn.col p x = a := by
  choose f sign largeAt using extreme M r k x
  let p : Probe M := ⟨f⟩
  refine ⟨p,fun F ↦ (large F).mono fun i h y m ↦ largeAt i y (h m),?_⟩
  obtain ⟨j,e⟩ := (EndColumn.read p x).exists
  exact e.symm.trans (sign j)

/-- Keep the support of a probe realizing the requested sign at x. -/
def target (k : Blue b) (r : Red a) (x : X) : Index M b :=
  let h := extremeProbe (M := M) k r x
  ⟨h.choose.support,h.choose,h.choose_spec.1,rfl⟩

/-- A representative with the specified sign may differ from the chosen representative. -/
theorem targetRealized (k : Blue b) (r : Red a) (x : X) :
    ∃ p : Probe M, Far p b ∧ p.support = (target (M := M) k r x).val ∧
      EndColumn.col p x = a :=
  let h := extremeProbe (M := M) k r x
  ⟨h.choose,h.choose_spec.1,rfl,h.choose_spec.2⟩

theorem targetMem (k : Blue b) (r : Red a) (x : X) :
    (target (M := M) k r x).val x := by
  obtain ⟨p,_,e,h⟩ := targetRealized (M := M) k r x
  rw [← e]
  exact (EndColumn.read p x).mono fun _ g ↦ (g.trans h).symm ▸ r

variable {x y : X}

theorem targetOfLabel (k : Blue b) (n : ¬ Interleaving M b) (f : Far s b) (r : Red a)
    (h : EndColumn.col s x = a) : (target (M := M) k r x).val = s.support := by
  obtain ⟨p,g,e,l⟩ := targetRealized (M := M) k r x
  exact e.symm.trans (unique k n g f (EndColumn.atPoint M x) r l h)

theorem miss (k : Blue b) (r : Red a) (h : M.L x y = a) :
    ¬ (target (M := M) k r x).val y := by
  obtain ⟨p,_,e,f⟩ := targetRealized (M := M) k r x
  rw [← e]
  intro hit
  obtain ⟨_,g,l⟩ := ((EndColumn.read p x).and hit).exists
  exact comparable M r h (g.trans f) l

theorem targetNe (k : Blue b) (r : Red a) {d : ℕ} (s : Red d) (h : M.L x y = a) :
    target (M := M) k r x ≠ target (M := M) k s y := by
  intro eq
  apply miss k r h
  rw [eq]
  exact targetMem k s y

theorem disjoint (k : Blue b) (h : M.L x y = 1) :
    target (M := M) k (.inl rfl) x ≠ target (M := M) k (.inl rfl) y ∧
    target (M := M) k (.inr rfl) x ≠ target (M := M) k (.inr rfl) y ∧
    target (M := M) k (.inl rfl) x ≠ target (M := M) k (.inr rfl) y :=
  ⟨targetNe k _ _ h,Ne.symm (targetNe k _ _ (rev (.inl rfl) h)),targetNe k _ _ h⟩

theorem lower [Nonempty X] (k : Blue b) [Fintype (Index M b)] :
    4 ≤ Fintype.card (Index M b) := by
  by_contra! bad
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Index M b) ≤ Fintype.card (Fin 3) by rw [Fintype.card_fin]; omega)
  apply noProperThree M (fun x ↦ e (target k (.inl rfl) x))
  rintro x y (h|h) eq
  · exact (disjoint k h).1 (e.injective eq)
  exact (disjoint k (show M.L y x = 1 from rev (.inr rfl) h)).1 (e.injective eq.symm)

end
end UnsignedEnd
end RACatalog.S0N2.RA79
