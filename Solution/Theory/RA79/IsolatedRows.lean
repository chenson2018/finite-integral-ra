/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.AscendingMiddles
import Mathlib.Data.Finset.Order

/-! # A blue chain separated by isolated limits -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {A : X → Prop}
  (free : ∀ x y a b, ¬ HalfGraph M x y a b)

/-- A finite test singles out this limit among all limits. -/
def Isolated (M : code.Rep X) (A : X → Prop) :=
  Limit M A ∧ ∃ F : Finset X, ∀ B, Limit M B → (∀ x ∈ F, A x ↔ B x) → A = B

include free in
/-- Removing a finite list of isolated points leaves a family in which
relative isolation can be promoted to isolation among all limits. -/
theorem infiniteIsolated [Nonempty X] : Set.Infinite {A | Isolated M A} := by
  classical
  intro fin
  let I := {A : X → Prop // Limit M A ∧ ¬ Isolated M A}
  have : Nonempty I := by
    by_contra n
    apply Vertex.noFiniteLimits free (fin.subset ?_)
    exact fun B b ↦ by_contra fun h ↦ n ⟨⟨B,b,h⟩⟩
  obtain ⟨i,F,t⟩ := isolatedLimit free (P := fun i : I ↦ i.val) fun i ↦ i.property.1
  let J := {A | Isolated M A}
  let := fin.fintype
  have diff (j : ↥J) : ∃ x, ¬ (i.val x ↔ j.val x) := by
    by_contra! h
    exact i.property.2 ((funext fun x ↦ propext (h x) : i.val = j.val).symm ▸ j.property)
  choose x d using diff
  refine i.property.2 ⟨i.property.1,F ∪ Finset.univ.image x,fun B b e ↦ ?_⟩
  by_cases h : Isolated M B
  · let j : ↥J := ⟨B,h⟩
    exact (d j (e _ (Finset.mem_union_right _ (Finset.mem_image_of_mem x
      (Finset.mem_univ j))))).elim
  exact t ⟨B,b,h⟩ fun u m ↦ e u (Finset.mem_union_left _ m)

/-- A whole infinite set of ordinary points represents the isolated
limit, with only finitely many errors in each row. -/
theorem Isolated.realizers (a : Isolated M A) :
    ∃ S : Set X, S.Infinite ∧ Forces M A (fun x ↦ x ∈ S) ∧
      ∀ t, Set.Finite {z | z ∈ S ∧ ¬ (A t ↔ Red (M.L t z))} := by
  classical
  obtain ⟨l,F,f⟩ := a
  let S := {z | ∀ x ∈ F, A x ↔ Red (M.L x z)}
  refine ⟨S,?_,⟨F,fun _ _ h ↦ h⟩,fun t ↦ ?_⟩
  · intro h
    obtain ⟨z,o,e⟩ := l (F ∪ h.toFinset)
    exact o (Finset.mem_union_right _ (h.mem_toFinset.mpr fun x m ↦
      e x (Finset.mem_union_left _ m)))
  by_contra inf
  obtain ⟨B,b⟩ := fromInfinite M inf
  obtain ⟨z,_,⟨s,n⟩,e⟩ := b (insert t F)
  have eq := f B b.limit fun x m ↦ (s x m).trans (e x (Finset.mem_insert_of_mem m)).symm
  exact n (eq.symm ▸ e t (Finset.mem_insert_self _ _))

include free in
private theorem rows [Nonempty X] :
    ∃ (A : X → Prop) (P : ℕ → X → Prop) (x : ℕ → X),
      (∀ i, Isolated M (P i)) ∧ (∀ i, ¬ (A (x i) ↔ P i (x i))) ∧
        ∀ i j, i < j → (A (x i) ↔ P j (x i)) := by
  classical
  let p := (infiniteIsolated free).natEmbedding
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨A,_,e⟩ := cluster (fun n ↦ (p n).val) U
  have more (F : Finset X) : ∃ n x, ¬ (A x ↔ (p n).val x) ∧
      ∀ t ∈ F, A t ↔ (p n).val t := by
    obtain ⟨i,h⟩ := (e F).exists
    obtain ⟨j,g,w⟩ := ((e F).and ((eventually_gt_atTop i).filter_mono
      (show (U : Filter ℕ) ≤ atTop from Ultrafilter.of_le _))).exists
    by_contra fail
    have eq (n) (s : ∀ t ∈ F, A t ↔ (p n).val t) : A = (p n).val := by
      funext x
      exact propext (by_contra fun v ↦ fail ⟨n,x,v,s⟩)
    exact w.ne (p.injective (Subtype.ext ((eq i h).symm.trans (eq j g))))
  let good (z : ℕ × X) := ¬ (A z.2 ↔ (p z.1).val z.2)
  let rel (z y : ℕ × X) := A z.2 ↔ (p y.1).val z.2
  have step (S : Finset (ℕ × X)) (_ : ∀ z ∈ S, good z) :
      ∃ y, good y ∧ ∀ z ∈ S, rel z y := by
    obtain ⟨n,x,d,g⟩ := more (S.image Prod.snd)
    exact ⟨(n,x),d,fun z m ↦ g _ (Finset.mem_image_of_mem _ m)⟩
  obtain ⟨s,h,r⟩ := exists_seq_of_forall_finset_exists good rel step
  exact ⟨A,fun i ↦ (p (s i).1).val,fun i ↦ (s i).2,fun i ↦ (p _).property,h,r⟩

include free in
/-- In a triangular array of limit memberships the off-diagonal
values on the two sides cannot differ. -/
theorem symmetricRows (P : ℕ → X → Prop) (x : ℕ → X)
    (p : ∀ i, Limit M (P i)) (a b : Prop)
    (u : ∀ i j, i < j → (P j (x i) ↔ a))
    (v : ∀ i j, i < j → (P i (x j) ↔ b)) : a ↔ b := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨B,h,e⟩ := cluster P U
  have value (i) : B (x i) ↔ a := by
    obtain ⟨j,g,w⟩ := ((e {x i}).and ((eventually_gt_atTop i).filter_mono
      (show (U : Filter ℕ) ≤ atTop from Ultrafilter.of_le _))).exists
    exact (g _ (by simp)).trans (u i j w)
  obtain ⟨S,t⟩ := h.positiveTest free p
  obtain ⟨k,bd⟩ := Finset.exists_le S
  have : Nonempty X := ⟨x 0⟩
  obtain ⟨⟨y,m⟩,z,n⟩ := (h.limit p).both
  constructor
  · intro r
    obtain ⟨i,l,c,_⟩ := t _ _ ((value (k+1)).mpr r) n
    exact (v i _ (Nat.lt_succ_of_le (bd i l))).mp c
  intro r
  by_contra s
  obtain ⟨i,l,_,c⟩ := t _ _ m (mt (value (k+1)).mp s)
  exact c ((v i _ (Nat.lt_succ_of_le (bd i l))).mpr r)

include free in
/-- Each isolated limit singles out one point of the blue chain.
The choice of membership or nonmembership is uniform. -/
theorem isolatedChain [Nonempty X] :
    ∃ (x : ℕ → X) (P : ℕ → X → Prop) (b : Prop), BlueChain M x ∧
      (∀ i, Isolated M (P i)) ∧ ∀ i j, P i (x j) ↔ (i = j ↔ b) := by
  classical
  obtain ⟨A,P,x,p,d,r⟩ := rows free
  let c (i j : ℕ) : Fin 5 × Prop × Prop :=
    (⟨M.L (x i) (x j),M.lt _ _⟩,A (x i),P i (x j))
  obtain ⟨k,⟨l,a,b⟩,inc,hom⟩ := thin c
  let y := x ∘ k
  let Q := P ∘ k
  have label (i j) (lt : i < j) : M.L (y i) (y j) = l.val :=
    congrArg (fun z : Fin 5 × Prop × Prop ↦ z.1.val) (hom i j lt)
  have ax (i) : A (y i) ↔ a :=
    (congrArg (fun z : Fin 5 × Prop × Prop ↦ z.2.1) (hom i (i+1) (by omega))).to_iff
  have u (i j) (lt : i < j) : Q j (y i) ↔ a :=
    (r _ _ (inc lt)).symm.trans (ax i)
  have v (i j) (lt : i < j) : Q i (y j) ↔ b :=
    (congrArg (fun z : Fin 5 × Prop × Prop ↦ z.2.2) (hom i j lt)).to_iff
  have iso (i) : Isolated M (Q i) := p _
  have eq := symmetricRows free Q y (fun i ↦ (iso i).1) a b u v
  have diag (i) : Q i (y i) ↔ ¬ a := by
    have e : ¬ (A (y i) ↔ Q i (y i)) := d _
    have t := ax i
    clear * - t e
    tauto
  have nz : l.val ≠ 0 := by
    intro n
    have same := (M.eq_zero_iff _ _).mp ((label 0 1 (by decide)).trans n)
    have t := u 0 1 (by decide)
    rw [same,diag] at t
    tauto
  have nr : ¬ Red l.val := fun z ↦ comparable M z (label 0 1 (by decide))
    (label 0 2 (by decide)) (by rw [label 1 2 (by decide)]; exact z)
  refine ⟨y,Q,¬ a,⟨_,by unfold Red at nr; omega,label⟩,iso,fun i j ↦ ?_⟩
  rcases lt_trichotomy i j with h|rfl|h
  · simp only [v i j h,h.ne, false_iff,not_not]
    exact eq.symm
  · simpa using diag i
  simp [u j i h,h.ne']

end RACatalog.S0N2.RA79.PageCover
