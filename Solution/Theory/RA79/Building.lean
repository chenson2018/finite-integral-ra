/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Rectangles

/-!
# Shift graphs on the blue edges of 79₈₃

Even on rows in a single signed red neighbourhood, covering a blue
relation by relations with nested rows requires infinitely many pieces.
A pair of edges is incompatible if neither cross entry is blue of the
chosen sign. The shift graph on ℕ maps homomorphically to this graph.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X I : Type*} (M : code.Rep X) {a b : ℕ}

/-- The blue edges from row j to column (i,j) and from row k to column
(j,k) cannot belong to the same relation with nested rows. The two
cross entries are off the diagonal. -/
structure ShiftArray (root : X) (a b : ℕ) (x : ℕ → X) (w : ℕ → ℕ → X) : Prop where
  sign : ∀ i, M.L root (x i) = a
  chain : ∀ i j, i < j → M.L (x i) (x j) = b
  left : ∀ i j, i < j → M.L (x i) (w i j) = 1
  edge : ∀ i j, i < j → M.L (x j) (w i j) = b
  later : ∀ i j k, i < j → j < k → x k ≠ w i j ∧ M.L (x k) (w i j) ≠ b

/-- Choose each new row extreme over all the previous rows and their
pair witnesses. This leaves all earlier blue edges incompatible with
the new edges having the appropriate first index. -/
theorem shiftArray (root : X) (ra : Red a) (blue : b = 3 ∨ b = 4) :
    ∃ x w, ShiftArray M root a b x w := by
  classical
  have pick (u v : X) : ∃ t, u ≠ v → M.L u t = 1 ∧ M.L v t = b := by
    by_cases ne : u ≠ v
    · obtain ⟨t,l,r⟩ := bracket M (.inl rfl) blue ne
      exact ⟨t,fun _ ↦ ⟨l,r⟩⟩
    exact ⟨root,fun h ↦ (ne h).elim⟩
  choose t spec using pick
  let D (F : Finset X) := F ∪ F.biUnion fun u ↦ F.image (t u)
  choose next hit high using fun F ↦ extreme M ra blue root (D F)
  let f : ℕ → Finset X := Nat.rec ∅ (fun _ s ↦ insert (next s) s)
  let x (i : ℕ) := next (f i)
  have mono : Monotone f := monotone_nat_of_le_succ fun i ↦ Finset.subset_insert _ _
  have mem {i j} (lt : i < j) : x i ∈ f j :=
    mono (show i+1 ≤ j from lt) (Finset.mem_insert_self _ _)
  have chain (i j) (ij : i < j) : M.L (x i) (x j) = b :=
    (high (f j) _ (Finset.mem_union_left _ (mem ij))).resolve_left
      (comparable M ra (hit _) (hit _))
  have pair (i j) (ij : i < j) := spec (x i) (x j) (by
    intro e
    have h := chain i j ij
    rw [e,M.L_self] at h
    omega)
  refine ⟨x,fun i j ↦ t (x i) (x j),fun _ ↦ hit _,chain,
    fun i j h ↦ (pair i j h).1,fun i j h ↦ (pair i j h).2,?_⟩
  intro i j k ij jk
  have h : Red (M.L (t (x i) (x j)) (x k)) ∨ M.L (t (x i) (x j)) (x k) = b :=
    high (f k) _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_,mem (ij.trans jk),Finset.mem_image_of_mem _ (mem jk)⟩))
  unfold Red at h
  constructor
  · intro e
    rw [e,M.L_self] at h
    omega
  rw [M.L_conv sound.lawful (t (x i) (x j)) (x k)]
  rcases h with (e | e) | e <;> rcases blue with rfl | rfl <;> rw [e] <;> decide

/-- In any finite colouring of blue edges there are two edges of one
colour with both cross entries off the diagonal and missing from blue. -/
theorem blueCross [Finite I] (root : X) (ra : Red a) (blue : b = 3 ∨ b = 4)
    (c : X → X → I) :
    ∃ x y u v, M.L root x = a ∧ M.L root y = a ∧ M.L x y = b ∧
      M.L x u = b ∧ M.L y v = b ∧ c x u = c y v ∧
      M.L x v = 1 ∧ y ≠ u ∧ M.L y u ≠ b := by
  obtain ⟨x,w,s⟩ := shiftArray M root ra blue
  obtain ⟨g,d,inc,same⟩ := thin fun i j ↦ c (x j) (w i j)
  have i := inc (show 0 < 1 by decide)
  have j := inc (show 1 < 2 by decide)
  exact ⟨_,_,_,_,s.sign _,s.sign _,s.chain _ _ j,s.edge _ _ i,s.edge _ _ j,
    (same 0 1 (by decide)).trans (same 1 2 (by decide)).symm,
    s.left _ _ j,s.later _ _ _ i j⟩

/-- No finite union of Ferrers relations can give blue on the indicated
rows. Each piece may use its own ordering of these rows, and the cover
can disagree with the network on the diagonal. -/
theorem noFerrersCover [Finite I] (root : X) (ra : Red a) (blue : b = 3 ∨ b = 4)
    (R : I → X → X → Prop)
    (nested : ∀ i x y, M.L root x = a → M.L root y = a →
      (∀ u, R i x u → R i y u) ∨ (∀ u, R i y u → R i x u))
    (cover : ∀ x y, M.L root x = a → x ≠ y → (M.L x y = b ↔ ∃ i, R i x y)) :
    False := by
  classical
  have ne {x y} (h : M.L x y = b) : x ≠ y := by
    intro e
    rw [e,M.L_self] at h
    omega
  obtain ⟨x,_,s⟩ := shiftArray M root ra blue
  obtain ⟨i₀,_⟩ := (cover _ _ (s.sign 1) (ne (s.edge 0 1 (by decide)))).mp
    (s.edge 0 1 (by decide))
  have pick (p q) : ∃ i, M.L root p = a → M.L p q = b → R i p q := by
    by_cases e : M.L root p = a ∧ M.L p q = b
    · obtain ⟨i,h⟩ := (cover _ _ e.1 (ne e.2)).mp e.2
      exact ⟨i,fun _ _ ↦ h⟩
    exact ⟨i₀,fun h k ↦ (e ⟨h,k⟩).elim⟩
  choose c chosen using pick
  obtain ⟨p,q,u,v,rp,rq,_,pu,qv,eq,pv,nqu,bad⟩ := blueCross M root ra blue c
  have left := chosen _ _ rp pu
  have right := chosen _ _ rq qv
  rw [← eq] at right
  rcases nested _ _ _ rp rq with h | h
  · exact bad ((cover _ _ rq nqu).mpr ⟨_,h _ left⟩)
  have npv := mt (M.eq_zero_iff p v).mpr (show M.L p v ≠ 0 by omega)
  have := (cover _ _ rp npv).mpr ⟨_,h _ right⟩
  omega

/-- Every signed red neighbourhood witnesses the obstruction in both
blue directions. -/
theorem catalogShiftArray {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X)
    (ra : Red a) (blue : b = 3 ∨ b = 4) :
    ∃ x w, ShiftArray (sound.repOfNetwork sat) root a b x w :=
  shiftArray _ root ra blue

end RACatalog.S0N2.RA79
