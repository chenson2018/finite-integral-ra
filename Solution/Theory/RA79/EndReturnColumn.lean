/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndTargetMaps
public import Solution.Theory.RA79.MissedPalette

/-! # A simultaneous column for a blue return between opposite ends -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
namespace EndColumn
noncomputable section
variable {X : Type*} {M : code.Rep X} {a : ℕ}

def paint (a : ℕ) (p q : Probe M) : Fin 5 := MissedTable.orient a 3 (p.L q)

private theorem pointTriangle (r : Red a) (x y z : X) :
    tri5 (MissedTable.orient a 3 (M.L x y)) (MissedTable.orient a 3 (M.L y z))
      (MissedTable.orient a 3 (M.L x z)) = true := by
  have law : ∀ i j k : Fin 5, code.cyc i j k = true →
      tri5 (MissedTable.orient a 3 i) (MissedTable.orient a 3 j)
        (MissedTable.orient a 3 k) = true := by
    rcases r with rfl|rfl <;> decide +kernel
  exact law ⟨_,M.lt x y⟩ ⟨_,M.lt y z⟩ ⟨_,M.lt x z⟩ (M.cyc x z y)

theorem triangle (r : Red a) (p q t : Probe M) :
    tri5 (paint a p q) (paint a q t) (paint a p t) = true := by
  obtain ⟨x,y,z,e,f,g⟩ := triple p q t
  unfold paint
  rw [← e,← f,← g]
  exact pointTriangle r x y z

/-- Choose the order of the two samples to realize a red edge while
preserving the whole finite test at each end. -/
private theorem redSamples (h l : Probe M) (edge : Red (h.L l) ∨ Red (l.L h))
    (F : Finset X) : ∃ y z, Red (M.L y z) ∧
      ∀ x ∈ F, M.L x y = col h x ∧ M.L x z = col l x := by
  have test (p : Probe M) : ∀ᶠ i in U X, ∀ x ∈ F, M.L x (p.val i) = col p x :=
    (eventually_all_finset F).mpr fun x _ ↦ read p x
  rcases edge with e|e
  · obtain ⟨i,u,f⟩ := ((test h).and (labels h l)).exists
    obtain ⟨j,v,g⟩ := ((test l).and f).exists
    exact ⟨_,_,g.symm ▸ e,fun x m ↦ ⟨u x m,v x m⟩⟩
  obtain ⟨j,v,f⟩ := ((test l).and (labels l h)).exists
  obtain ⟨i,u,g⟩ := ((test h).and f).exists
  exact ⟨_,_,reverseRed M (g.symm ▸ e),fun x m ↦ ⟨u x m,v x m⟩⟩

/-- Each finite test has a single middle point, fresh on the test. -/
private theorem returnTest (r : Red a) (h l : Probe M) (high : Far h 3) (low : Far l 4)
    (edge : Red (h.L l) ∨ Red (l.L h)) (F : Finset X) :
    ∃ m, ∀ x ∈ F, MissedTable.orient a 3 (M.L x m) ≠ 0 ∧
      tri5 (MissedTable.orient a 3 (col h x)) 3 (MissedTable.orient a 3 (M.L x m)) = true ∧
      tri5 (MissedTable.orient a 3 (M.L x m)) 3 (MissedTable.orient a 3 (col l x)) = true := by
  obtain ⟨y,z,e,t⟩ := redSamples h l edge F
  obtain ⟨m,ym,mz⟩ := middle M (.inl rfl) e
  have three : MissedTable.orient a 3 3 = 3 := by rcases r with rfl|rfl <;> rfl
  refine ⟨m,fun x hx ↦ ?_⟩
  obtain ⟨u,v⟩ := t x hx
  have ne : M.L x m ≠ 0 := by
    intro eq
    have Y := values high (atPoint M x)
    have Z := values low (atPoint M x)
    rw [← (M.eq_zero_iff _ _).mp eq] at ym mz
    change Red (col h x) ∨ col h x = 3 at Y
    change Red (col l x) ∨ col l x = 4 at Z
    rw [← u,flip M (.inl rfl) ym] at Y
    rw [← v,mz] at Z
    unfold Red at Y Z
    omega
  have b := pointTriangle (M := M) r x y m
  have c := pointTriangle (M := M) r x m z
  rw [u,ym,three] at b
  rw [v,mz,three] at c
  refine ⟨?_,b,c⟩
  unfold MissedTable.orient
  split_ifs <;> first | contradiction | decide

/-- Probe labels read the pointwise column on a large set of samples. -/
theorem colLabels (p q : Probe M) : ∀ᶠ i in U X, col q (p.val i) = p.L q := by
  apply (labels p q).mono
  intro i e
  obtain ⟨_,f,g⟩ := ((read q (p.val i)).and e).exists
  exact f.symm.trans g

/-- All probes read the same return column, including on pairs of probes. -/
theorem returnProbe (r : Red a) (h l : Probe M) (high : Far h 3) (low : Far l 4)
    (edge : Red (h.L l) ∨ Red (l.L h)) :
    ∃ t : Probe M, (∀ p, paint a p t ≠ 0) ∧
      (∀ p, tri5 (paint a p h) 3 (paint a p t) = true) ∧
      (∀ p, tri5 (paint a p t) 3 (paint a p l) = true) := by
  choose m test using returnTest r h l high low edge
  let t : Probe M := ⟨m⟩
  have all (p : Probe M) : paint a p t ≠ 0 ∧ tri5 (paint a p h) 3 (paint a p t) = true ∧
      tri5 (paint a p t) 3 (paint a p l) = true := by
    obtain ⟨i,u,v,f⟩ := ((colLabels p h).and ((colLabels p l).and (labels p t))).exists
    obtain ⟨j,g,w⟩ := (f.and (large {p.val i})).exists
    have b := test j _ (w (Finset.mem_singleton_self _))
    change M.L (p.val i) (m j) = p.L t at g
    rw [g,u,v] at b
    exact b
  exact ⟨t,fun p ↦ (all p).1,fun p ↦ (all p).2.1,fun p ↦ (all p).2.2⟩

/-- All probes read the same return column, including on pairs of probes. -/
theorem returnColumn (r : Red a) (h l : Probe M) (high : Far h 3) (low : Far l 4)
    (edge : Red (h.L l) ∨ Red (l.L h)) :
    ∃ A : Probe M → Fin 5, (∀ p, A p ≠ 0) ∧
      (∀ p, tri5 (paint a p h) 3 (A p) = true) ∧
      (∀ p, tri5 (A p) 3 (paint a p l) = true) ∧
      (∀ p q, tri5 (paint a p q) (A q) (A p) = true) := by
  obtain ⟨t,n,u,v⟩ := returnProbe r h l high low edge
  exact ⟨fun p ↦ paint a p t,n,u,v,fun p q ↦ triangle r p q t⟩

end
end EndColumn
end RACatalog.S0N2.RA79
