/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ManyAnchors
public import Solution.Theory.RA79.LocalSplitters

/-!
# An ordered set of points distinguishing a countable alphabet

One row per letter suffices. The entry depends only on whether the
letter comes before, at, or after the row index. Its colour on the
diagonal differs from the colour strictly to the right.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal EndColumn
variable {X : Type*} {M : code.Rep X} {b : ℕ}

private theorem colourAt (i : Index M b) (x : X) :
    Red (col (pick i) x) ↔ i.val x := by
  refine ⟨fun r ↦ ?_,redAtIndex⟩
  rw [← picked i]
  exact (read (pick i) x).mono fun _ e ↦ e.symm ▸ r

/-- Select a distinct sequence of letters and points with a uniform
comparison table, starting from any countable list of different supports. -/
theorem alphabetTable [Nonempty X] (J : ℕ ↪ Index M b) :
    ∃ (f : ℕ → ℕ) (z : ℕ → X) (l d r : ℕ), StrictMono f ∧ BlueChain M z ∧
      (¬ (Red d ↔ Red r)) ∧ ∀ i j, col (pick (J (f j))) (z i) =
        if j < i then l else if j = i then d else r := by
  classical
  let lab (x : X) (i : ℕ) : Fin 5 :=
    ⟨col (pick (J i)) x,by
      obtain ⟨_,e⟩ := (read (pick (J i)) x).exists
      rw [← e]; exact M.lt _ _⟩
  have split (i j : ℕ) : ∃ x, i < j → ¬ (Red (lab x i).val ↔ Red (lab x j).val) := by
    by_cases ij : i < j
    · by_contra! all
      apply ij.ne
      apply J.injective
      apply Subtype.ext
      exact funext fun x ↦ propext ((colourAt _ _).symm.trans ((all x).2.trans (colourAt _ _)))
    exact ⟨Classical.arbitrary X,fun h ↦ (ij h).elim⟩
  choose p diff using split
  obtain ⟨g,⟨u,v,r,l⟩,inc,same⟩ := thinTriple fun i j k ↦
    (lab (p i j) i,lab (p i j) j,lab (p i j) k,lab (p j k) i)
  let Z (i : ℕ) := p (g (2*i)) (g (2*i+1))
  have diag (i) : lab (Z i) (g (2*i)) = u ∧ lab (Z i) (g (2*i+1)) = v := by
    have s := same (2*i) (2*i+1) (2*i+2) (by omega) (by omega)
    exact ⟨congrArg Prod.fst s,congrArg (fun w ↦ w.2.1) s⟩
  have uv := diff _ _ (inc (show 2*0 < 2*0+1 by decide))
  change ¬ (Red (lab (Z 0) _).val ↔ Red (lab (Z 0) _).val) at uv
  rw [(diag 0).1,(diag 0).2] at uv
  have chooseSide : ∃ (e : ℕ) (d : Fin 5), e ≤ 1 ∧ (¬ (Red d.val ↔ Red r.val)) ∧
      ∀ i, lab (Z i) (g (2*i+e)) = d := by
    by_cases a : Red u.val ↔ Red r.val
    · exact ⟨1,v,le_rfl,fun h ↦ uv (a.trans h.symm),fun i ↦ (diag i).2⟩
    exact ⟨0,u,by decide,a,fun i ↦ (diag i).1⟩
  obtain ⟨e,d,small,ne,atD⟩ := chooseSide
  let f (i) := g (2*i+e)
  have up : StrictMono f := fun _ _ h ↦ inc (by omega)
  have right (i j : ℕ) (ij : i < j) : lab (Z i) (f j) = r :=
    congrArg (fun w ↦ w.2.2.1) (same (2*i) (2*i+1) (2*j+e) (by omega) (by omega))
  have left (i j : ℕ) (ij : j < i) : lab (Z i) (f j) = l :=
    congrArg (fun w ↦ w.2.2.2) (same (2*j+e) (2*i) (2*i+1) (by omega) (by omega))
  obtain ⟨h,t,mono,eq⟩ := thin fun i j ↦ (⟨M.L (Z i) (Z j),M.lt _ _⟩ : Fin 5)
  have edges (i j) (ij : i < j) : M.L (Z (h i)) (Z (h j)) = t.val :=
    congrArg Fin.val (eq i j ij)
  have nz : t.val ≠ 0 := by
    intro zero
    have z := (M.eq_zero_iff _ _).mp ((edges 0 1 (by decide)).trans zero)
    have a := right _ _ (mono (show 0 < 1 by decide))
    rw [z] at a
    exact ne (by rw [← a]; unfold f; rw [atD])
  have nr : ¬ Red t.val := fun q ↦ comparable M q (edges 0 1 (by decide))
    (edges 0 2 (by decide)) (by rw [edges 1 2 (by decide)]; exact q)
  refine ⟨f ∘ h,Z ∘ h,l.val,d.val,r.val,up.comp mono,
    ⟨t.val,by unfold Red at nr; omega,edges⟩,ne,fun i j ↦ ?_⟩
  split
  · rename_i ji; exact congrArg Fin.val (left _ _ (mono ji))
  split
  · rename_i ji; subst j; exact congrArg Fin.val (atD (h i))
  exact congrArg Fin.val (right _ _ (mono (show i < j by omega)))

/-- In the original representation a countable alphabet works with
any finite number of common ordinary anchors. Observation sets can
vary at every position, as can the finite tests for extremality. -/
theorem orderedAlphabet [Nonempty X] [Infinite (Index M b)] (k : Blue b) :
    ∃ (a : ℕ) (S : Set X), Red a ∧ S.Infinite ∧ ∀ F : Finset X, (↑F : Set X) ⊆ S →
      ∃ (z : ℕ → X) (l d r : ℕ), BlueChain M z ∧ (¬ (Red d ↔ Red r)) ∧
        ∀ (word : ℕ → ℕ) (rows : ℕ → Finset ℕ) (tests : ℕ → Finset X),
        ∃ w : ℕ → X, (∀ i j, i < j → M.L (w i) (w j) = b) ∧
          (∀ n, Extreme M (tests n) b (w n)) ∧
          (∀ n, ∀ p ∈ F, M.L p (w n) = a) ∧
          ∀ n, ∀ i ∈ rows n, M.L (z i) (w n) =
            if word n < i then l else if word n = i then d else r := by
  classical
  let J := Infinite.natEmbedding (Index M b)
  obtain ⟨a,S,h,inf,serve⟩ := manyAnchorWords k J
  refine ⟨a,S,h,inf,fun F sub ↦ ?_⟩
  obtain ⟨K,readWord⟩ := serve F sub
  obtain ⟨f,z,l,d,r,_,chain,distinct,table⟩ := alphabetTable (K.trans J)
  refine ⟨z,l,d,r,chain,distinct,fun word rows tests ↦ ?_⟩
  obtain ⟨w,anchor,labels,blue⟩ := readWord (f ∘ word)
    (fun n ↦ tests n ∪ (rows n).image z)
  refine ⟨w,blue,fun n x hx ↦ ?_,anchor,fun n i hi ↦ ?_⟩
  · rw [labels n x (Finset.mem_union_left _ hx)]
    exact values (far _) (atPoint M x)
  exact (labels n _ (Finset.mem_union_right _ (Finset.mem_image_of_mem z hi))).trans
    (table i (word n))

end RACatalog.S0N2.RA79.UnsignedEnd
