/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IncomingCapacity

/-!
# Common ordinary anchors for an infinite family of supports

Start with *any* infinite selection at one end. There is an infinite set
of ordinary points and a single red sign such that every finite subset
of these points sees infinitely many of the selected columns in that sign.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal EndColumn

variable {X I : Type*} {M : code.Rep X} {b : ℕ}

private theorem blockAtLimit (V : Ultrafilter I) {A : I → X → Prop}
    (h : ∀ i, Block M (A i)) : Block M (fun x ↦ ∀ᶠ i in (V : Filter I), A i x) := by
  intro x hx
  by_contra! bad
  obtain ⟨y,hy,e⟩ := bad 1 (.inl rfl)
  obtain ⟨z,hz,f⟩ := bad 2 (.inr rfl)
  obtain ⟨i,a,c,d⟩ := (hx.and (hy.and hz)).exists
  obtain ⟨_,r,n⟩ := h i x a
  exact r.elim (fun t ↦ n y c (e.trans t.symm)) (fun t ↦ n z d (f.trans t.symm))

private theorem manyAtLimit [Nonempty X] (k : Blue b) (J : I → Index M b)
    (V : Ultrafilter I) :
    ∃ a, Red a ∧ Set.Infinite {x | ∀ᶠ i in (V : Filter I), col (pick (J i)) x = a} := by
  classical
  choose A B h g c using fun i ↦ outsideSupport k (J i)
  let S (a : ℕ) := {x | ∀ᶠ i in (V : Filter I), col (pick (J i)) x = a}
  have big : (S 1 ∪ S 2).Infinite := by
    intro fin
    apply noCofiniteCover M fin.toFinset _ (blockAtLimit V h) (blockAtLimit V g)
    intro x hx
    apply Ultrafilter.eventually_or.mp
    apply Or.resolve_left (a := ∀ᶠ i in (V : Filter I), Red (col (pick (J i)) x))
    · apply Ultrafilter.eventually_or.mp
      exact Eventually.of_forall fun i ↦ (c i x).imp_left redAtIndex
    exact fun r ↦ hx (fin.mem_toFinset.mpr (Ultrafilter.eventually_or.mp r))
  exact (Set.infinite_union.mp big).elim (fun h ↦ ⟨1,.inl rfl,h⟩) (fun h ↦ ⟨2,.inr rfl,h⟩)

/-- The anchors and the sign are chosen before the finite request. -/
theorem manyAnchors [Nonempty X] [Infinite I] (k : Blue b) (J : I → Index M b) :
    ∃ (a : ℕ) (S : Set X), Red a ∧ S.Infinite ∧ ∀ F : Finset X, (↑F : Set X) ⊆ S →
      Set.Infinite {i | ∀ x ∈ F, col (pick (J i)) x = a} := by
  classical
  let V := Ultrafilter.of (cofinite : Filter I)
  obtain ⟨a,r,h⟩ := manyAtLimit k J V
  refine ⟨a,_,r,h,fun F sub fin ↦ ?_⟩
  have hit : ∀ᶠ i in (V : Filter I), ∀ x ∈ F, col (pick (J i)) x = a :=
    (eventually_all_finset F).mpr fun x e ↦ sub e
  have miss : ∀ᶠ i in (cofinite : Filter I), ¬ ∀ x ∈ F, col (pick (J i)) x = a :=
    eventually_cofinite.mpr (by simpa only [not_not] using fin)
  obtain ⟨i,t,u⟩ := (hit.and (miss.filter_mono (Ultrafilter.of_le _))).exists
  exact u t

open scoped Classical in
/-- The test on a sample may depend on all earlier points of the chain. -/
theorem chainOfProbes {a : ℕ} (r : Red a) (J : ℕ → Probe M) {p : X}
    (high : ∀ n, Far (J n) b) (common : ∀ n, col (J n) p = a)
    (P : ℕ → Finset X → X → Prop)
    (test : ∀ n F, ∀ᶠ i in U X, P n F ((J n).val i)) :
    ∃ w : ℕ → X, (∀ n, M.L p (w n) = a ∧
      P n (Finset.univ.image fun i : Fin n ↦ w i.val) (w n)) ∧
      ∀ i j, i < j → M.L (w i) (w j) = b := by
  classical
  have step (n : ℕ) (F : Finset X) : ∃ y, M.L p y = a ∧
      P n F y ∧ Extreme M F b y := by
    let t := J n
    obtain ⟨i,h,e,f⟩ := ((read t p).and ((test n F).and (high n F))).exists
    exact ⟨t.val i,h.trans (common n),e,f⟩
  choose next ok using step
  let add (n : ℕ) (f : ∀ i, i < n → X) :=
    next n (Finset.univ.image fun i : Fin n ↦ f i.val i.isLt)
  let w := Nat.strongRec (motive := fun _ ↦ X) add
  have rule (n) : w n = next n (Finset.univ.image fun i : Fin n ↦ w i.val) :=
    Nat.strongRec_eq add n
  have spec (n) := ok n (Finset.univ.image fun i : Fin n ↦ w i.val)
  have atStep (n) : M.L p (w n) = a ∧
      P n (Finset.univ.image fun i : Fin n ↦ w i.val) (w n) ∧
      Extreme M (Finset.univ.image fun i : Fin n ↦ w i.val) b (w n) := by
    rw [rule n]
    exact spec n
  refine ⟨w,fun n ↦ ⟨(atStep n).1,(atStep n).2.1⟩,fun i j ij ↦ ?_⟩
  exact ((atStep j).2.2 (w i) (Finset.mem_image.mpr ⟨⟨i,ij⟩,Finset.mem_univ _,rfl⟩)).resolve_left
    (comparable M r (atStep i).1 (atStep j).1)

/-- Realize any sequence of columns sharing one red sign at a point.
The finite tests can vary arbitrarily from step to step. -/
theorem chainOfSharedSign {a : ℕ} (r : Red a) (J : ℕ → Index M b) {p : X}
    (common : ∀ n, col (pick (J n)) p = a) (T : ℕ → Finset X) :
    ∃ w : ℕ → X, (∀ n, M.L p (w n) = a ∧ ∀ x ∈ T n, M.L x (w n) = col (pick (J n)) x) ∧
      ∀ i j, i < j → M.L (w i) (w j) = b := by
  apply chainOfProbes r (fun n ↦ pick (J n)) (fun n ↦ far (J n)) common
    (fun n _ y ↦ ∀ x ∈ T n, M.L x y = col (pick (J n)) x)
  exact fun n _ ↦ (eventually_all_finset _).mpr fun x _ ↦ read (pick (J n)) x

/-- Any infinite collection of unsigned supports admits countably many
different letters. On every finite request for common anchors the choice
of letters is independent of both the word and its observation sets. -/
theorem manyAnchorWords [Nonempty X] [Infinite I] (k : Blue b) (J : I ↪ Index M b) :
    ∃ (a : ℕ) (S : Set X), Red a ∧ S.Infinite ∧ ∀ F : Finset X, (↑F : Set X) ⊆ S →
      ∃ K : ℕ ↪ I, ∀ (word : ℕ → ℕ) (T : ℕ → Finset X), ∃ w : ℕ → X,
        (∀ n, ∀ p ∈ F, M.L p (w n) = a) ∧
        (∀ n, ∀ x ∈ T n, M.L x (w n) = col (pick (J (K (word n)))) x) ∧
        ∀ i j, i < j → M.L (w i) (w j) = b := by
  classical
  obtain ⟨a,S,r,big,h⟩ := manyAnchors k J
  obtain ⟨p,hp⟩ := big.nonempty
  refine ⟨a,S,r,big,fun F sub ↦ ?_⟩
  have inf := h (insert p F) (by simpa using Set.insert_subset hp sub)
  let K := inf.natEmbedding _
  refine ⟨K.trans (Function.Embedding.subtype _),fun word T ↦ ?_⟩
  obtain ⟨w,e,f⟩ := chainOfSharedSign r (fun i ↦ J (K (word i)).val) (p := p)
    (fun i ↦ (K (word i)).property p (by simp)) (fun i ↦ F ∪ T i)
  exact ⟨w,fun i q hq ↦ ((e i).2 q (Finset.mem_union_left _ hq)).trans
    ((K (word i)).property q (Finset.mem_insert_of_mem hq)),
    fun i x hx ↦ (e i).2 x (Finset.mem_union_right _ hx),f⟩

end RACatalog.S0N2.RA79.UnsignedEnd
