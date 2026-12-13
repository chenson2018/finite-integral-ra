/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IsolatedRows

/-! # Infinitely many witnesses for each row of a matching or its complement -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {x : ℕ → X} {P : ℕ → X → Prop} {b : Prop}
  (free : ∀ x y a b, ¬ HalfGraph M x y a b)

include free in
/-- Select realizations with the correct behaviour on a large set of
future rows, as well as on the finite rows already chosen. -/
private theorem future (bx : BlueChain M x) (p : ∀ i, Limit M (P i))
    (m : ∀ i j, P i (x j) ↔ (i = j ↔ b)) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ∀ i, Forces M (P i) (fun y ↦ ∀ᶠ j in (U : Filter ℕ), Red (M.L (x j) y) ↔ ¬ b) := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let f : Filter ℕ := U
  have le : f ≤ atTop := Ultrafilter.of_le _
  obtain ⟨A,_,e⟩ := cluster (fun j y ↦ Red (M.L y (x j))) U
  have pick (F : Finset X) (i : ℕ) : ∃ j, i < j ∧ x j ∉ F ∧ ∀ t ∈ F,
      A t ↔ Red (M.L t (x j)) := by
    have g := F.finite_toSet.preimage (chainInjective M bx).injOn
    obtain ⟨n,h⟩ := g.bddAbove
    obtain ⟨j,u,v⟩ := ((e F).and ((eventually_gt_atTop (max i n)).filter_mono le)).exists
    exact ⟨j,by omega,fun z ↦ (not_le_of_gt (show n < j by omega)) (h z),u⟩
  have a : Limit M A := fun F ↦ by obtain ⟨j,_,o,t⟩ := pick F 0; exact ⟨_,o,t⟩
  refine ⟨U,le,fun i ↦ ?_⟩
  have hit : From M A (P i) ↔ ¬ b := by
    constructor
    · intro z hb
      obtain ⟨F,t⟩ := ((contact free a (p i)).mp z).reciprocal free (fun _ h ↦ h)
      obtain ⟨j,h,o,s⟩ := pick F i
      exact h.ne ((m i j).mp (t _ o s) |>.mpr hb)
    intro n F
    obtain ⟨j,h,o,s⟩ := pick F i
    exact ⟨_,o,(m i j).mpr (iff_of_false h.ne n),s⟩
  have force : Forces M (P i) (fun y ↦ A y ↔ ¬ b) := by
    by_cases hb : b
    · have n : ¬ From M (P i) A := fun r ↦ hit.mp ((contact free a (p i)).mpr r) hb
      obtain ⟨F,t⟩ := not_forall.mp n
      exact ⟨F,fun y o g ↦ iff_of_false (fun h ↦ t ⟨y,o,h,g⟩) (not_not.mpr hb)⟩
    obtain ⟨F,t⟩ := (hit.mpr hb).reciprocal free (fun _ h ↦ h)
    exact ⟨F,fun y o g ↦ iff_of_true (t y o g) hb⟩
  obtain ⟨F,t⟩ := force
  refine ⟨F,fun y o v ↦ (e {y}).mono fun j g ↦ ?_⟩
  have h := t y o v
  exact (show Red (M.L (x j) y) ↔ Red (M.L y (x j)) from
    ⟨reverseRed M,reverseRed M⟩).trans ((g y (by simp)).symm.trans h)

include free in
/-- Enforce an additional relation from every earlier selection to
every later one. Stage n selects a point for each of groups 0 to n. -/
theorem simultaneousOrdered (bx : BlueChain M x) {S : ℕ → Set X} (R : X → X → Prop)
    (family : ∀ i, ∀ F : Finset X, ∃ y ∉ F, y ∈ S i ∧
      (∀ t ∈ F, P i t ↔ Red (M.L t y)) ∧ (∀ t ∈ F, (∃ j, t ∈ S j) → R t y))
    (m : ∀ i j, P i (x j) ↔ (i = j ↔ b)) :
    ∃ (g : ℕ → ℕ) (y : ℕ → ℕ → X), StrictMono g ∧ (∀ i, Function.Injective (y i)) ∧
      (∀ i j n, Red (M.L (x (g j)) (y i n)) ↔ (i = j ↔ b)) ∧
      (∀ i n, y i n ∈ S (g i)) ∧ ∀ i n j l, i+n < j+l → R (y i n) (y j l) := by
  classical
  have lim (i) : Limit M (P i) := by
    intro F
    obtain ⟨y,o,_,t,_⟩ := family i F
    exact ⟨y,o,t⟩
  obtain ⟨U,le,h⟩ := future free bx lim m
  let T := ℕ × (ℕ → X)
  let good (q : T) := ∀ i ≤ q.1, q.2 i ∈ S i ∧
    (∀ᶠ j in (U : Filter ℕ), Red (M.L (x j) (q.2 i)) ↔ ¬ b) ∧
      ∀ j ≤ q.1, Red (M.L (x j) (q.2 i)) ↔ (i = j ↔ b)
  let rel (q r : T) := q.1 < r.1 ∧ ∀ i ≤ q.1, q.2 i ≠ r.2 i ∧
    (Red (M.L (x r.1) (q.2 i)) ↔ ¬ b) ∧ ∀ j, R (q.2 i) (r.2 j)
  have more (F : Finset T) (ok : ∀ q ∈ F, good q) :
      ∃ r, good r ∧ ∀ q ∈ F, rel q r := by
    have late : ∀ᶠ j in (U : Filter ℕ), ∀ q ∈ F, q.1 < j ∧
        ∀ i ∈ Finset.range (q.1+1), Red (M.L (x j) (q.2 i)) ↔ ¬ b := by
      apply (eventually_all_finset F).mpr
      intro q l
      exact ((eventually_gt_atTop q.1).filter_mono le).and
        ((eventually_all_finset _).mpr fun i s ↦ (ok q l i (by simpa using s)).2.1)
    obtain ⟨j,u⟩ := late.exists
    choose E test using h
    let past := F.biUnion fun q ↦ (Finset.range (q.1+1)).image q.2
    have mem (q : T) (a : q ∈ F) (i) (s : i ≤ q.1) : q.2 i ∈ past :=
      Finset.mem_biUnion.mpr ⟨q,a,Finset.mem_image_of_mem _ (by simpa)⟩
    let L (i : ℕ) := E i ∪ past ∪ (Finset.range (j+1)).image x
    choose z o v t order using fun i ↦ family i (L i)
    refine ⟨(j,z),fun i _ ↦ ⟨v i,test i _ (fun s ↦ o i (by simp [L,s]))
      (fun w s ↦ t i w (by simp [L,s])),fun k l ↦ ?_⟩,fun q a ↦
        ⟨(u q a).1,fun i s ↦ ⟨?_,(u q a).2 i (by simpa using s),fun k ↦
          order k _ (Finset.mem_union_left _ (Finset.mem_union_right _ (mem q a i s)))
            ⟨_,(ok q a i s).1⟩⟩⟩⟩
    · exact (t i _ (Finset.mem_union_right _ (Finset.mem_image_of_mem x
        (by simpa using (show k ≤ j from l) : k ∈ Finset.range (j+1))))).symm.trans (m i k)
    change q.2 i ≠ z i
    intro eq
    exact o i (Finset.mem_union_left _ (Finset.mem_union_right _ (eq ▸ mem q a i s)))
  obtain ⟨s,c,r⟩ := exists_seq_of_forall_finset_exists good rel more
  let g (i) := (s i).1
  have inc : StrictMono g := fun _ _ l ↦ (r _ _ l).1
  let y (i n : ℕ) := (s (i+n)).2 (g i)
  have qa (i n : ℕ) := c (i+n) (g i) (inc.monotone (by omega : i ≤ i+n))
  have inj (i) : Function.Injective (y i) := by
    have ne (n l : ℕ) (lt : n < l) : y i n ≠ y i l :=
      ((r (i+n) (i+l) (by omega)).2 (g i) (inc.monotone (by omega : i ≤ i+n))).1
    intro n l e
    rcases lt_trichotomy n l with h'|h'|h'
    · exact (ne _ _ h' e).elim
    · exact h'
    exact (ne _ _ h' e.symm).elim
  refine ⟨g,y,inc,inj,fun i j n ↦ ?_,fun i n ↦ (qa i n).1,fun i n j l u ↦
    ((r _ _ u).2 _ (inc.monotone (by omega : i ≤ i+n))).2.2 (g j)⟩
  · by_cases l : j ≤ i+n
    · exact ((qa i n).2.2 (g j) (inc.monotone l)).trans
        (by rw [inc.injective.eq_iff])
    have z := ((r (i+n) j (by omega)).2 (g i) (inc.monotone (by omega : i ≤ i+n))).2
    exact z.1.trans (by simp [show i ≠ j by omega])

include free in
/-- Each group can be selected inside an arbitrary family realizing
its own limit. This also works for nonisolated limits. -/
theorem simultaneousIn (bx : BlueChain M x) {S : ℕ → Set X}
    (family : ∀ i, From M (P i) (fun y ↦ y ∈ S i))
    (m : ∀ i j, P i (x j) ↔ (i = j ↔ b)) :
    ∃ (g : ℕ → ℕ) (y : ℕ → ℕ → X), StrictMono g ∧ (∀ i, Function.Injective (y i)) ∧
      (∀ i j n, Red (M.L (x (g j)) (y i n)) ↔ (i = j ↔ b)) ∧
      ∀ i n, y i n ∈ S (g i) := by
  have pick (i) (F : Finset X) : ∃ y ∉ F, y ∈ S i ∧
      (∀ t ∈ F, P i t ↔ Red (M.L t y)) ∧ (∀ t ∈ F, (∃ j, t ∈ S j) → True) := by
    obtain ⟨y,o,v,t⟩ := family i F
    exact ⟨y,o,v,t,by simp⟩
  obtain ⟨g,y,inc,inj,r,p,_⟩ := simultaneousOrdered free bx (S := S) (fun _ _ ↦ True) pick m
  exact ⟨g,y,inc,inj,r,p⟩

include free in
theorem simultaneousColumns (bx : BlueChain M x) (p : ∀ i, Isolated M (P i))
    (m : ∀ i j, P i (x j) ↔ (i = j ↔ b)) :
    ∃ (g : ℕ → ℕ) (y : ℕ → ℕ → X), StrictMono g ∧ (∀ i, Function.Injective (y i)) ∧
      (∀ i j n, Red (M.L (x (g j)) (y i n)) ↔ (i = j ↔ b)) ∧
      ∀ i t, Set.Finite {n | ¬ (P (g i) t ↔ Red (M.L t (y i n)))} := by
  classical
  choose S _ goodS err using fun i ↦ (p i).realizers
  obtain ⟨g,y,inc,inj,table,take⟩ := simultaneousIn free bx (S := S)
    (fun i ↦ (goodS i).fromLimit (p i).1) m
  refine ⟨g,y,inc,inj,table,fun i t ↦ ?_⟩
  exact ((err (g i) t).preimage (inj i).injOn).subset fun n w ↦ ⟨take i n,w⟩

private theorem oneColour {Y : Type*} [Finite Y] (f : ℕ → Y) :
    ∃ (k : ℕ → ℕ) (c : Y), StrictMono k ∧ ∀ i, f (k i) = c := by
  obtain ⟨k,c,m,h⟩ := thin (fun i _ ↦ f i)
  exact ⟨k,c,m,fun i ↦ h i (i+1) (by omega)⟩

/-- A matching or its complement between a blue chain and infinite
groups in one signed red neighbourhood. Each group converges to a
separate isolated limit. -/
def InfiniteColumns (M : code.Rep X) :=
  ∃ (x : ℕ → X) (y : ℕ → ℕ → X) (P : ℕ → X → Prop) (b : Prop) (z : X) (d a : ℕ),
    BlueChain M x ∧ Red d ∧ (∀ i n, M.L (y i n) z = d ∧ M.L (x i) (y i n) = a) ∧
    (∀ i, Function.Injective (y i)) ∧
    (∀ i j n, Red (M.L (x j) (y i n)) ↔ (i = j ↔ b)) ∧
    (∀ i, Isolated M (P i)) ∧ ∀ i t, Set.Finite {n | ¬ (P i t ↔ Red (M.L t (y i n)))}

include free in
theorem infiniteColumns [Nonempty X] : InfiniteColumns M := by
  classical
  obtain ⟨x,P,b,bx,p,m⟩ := isolatedChain free
  obtain ⟨g,y,inc,inj,table,err⟩ := simultaneousColumns free bx p m
  obtain ⟨F,_,h⟩ := dominatingAway M ∅
  choose t mem hit using h
  let c (i n : ℕ) : ↥F × Fin 5 × Fin 5 :=
    (⟨t (y i n),mem _⟩,⟨M.L (y i n) (t (y i n)),M.lt _ _⟩,
      ⟨M.L (x (g i)) (y i n),M.lt _ _⟩)
  choose k col seq row using fun i ↦ oneColour (c i)
  obtain ⟨l,⟨z,d,a⟩,up,all⟩ := oneColour col
  let w (i n : ℕ) := y (l i) (k (l i) n)
  have signs (i n) : M.L (w i n) z.val = d.val ∧ M.L (x (g (l i))) (w i n) = a.val := by
    have e := (row (l i) n).trans (all i)
    have u : t (w i n) = z.val := congrArg (fun q : ↥F × Fin 5 × Fin 5 ↦ q.1.val) e
    exact ⟨by rw [← u]; exact congrArg (fun q : ↥F × Fin 5 × Fin 5 ↦ q.2.1.val) e,
      congrArg (fun q : ↥F × Fin 5 × Fin 5 ↦ q.2.2.val) e⟩
  have r : Red d.val := by
    have e := (row (l 0) 0).trans (all 0)
    exact (congrArg (fun q : ↥F × Fin 5 × Fin 5 ↦ q.2.1.val) e :
      M.L (w 0 0) (t (w 0 0)) = d.val) ▸ hit (w 0 0)
  obtain ⟨s,blue,lab⟩ := bx
  refine ⟨x ∘ g ∘ l,w,P ∘ g ∘ l,b,z.val,d.val,a.val,⟨s,blue,fun i j u ↦ lab _ _ (inc (up u))⟩,
    r,signs,fun i ↦ (inj _).comp (seq _).injective,fun i j n ↦ ?_,fun _ ↦ p _,fun i v ↦ ?_⟩
  · exact (table (l i) (l j) (k (l i) n)).trans (by rw [up.injective.eq_iff])
  exact (err (l i) v).preimage (seq (l i)).injective.injOn

end RACatalog.S0N2.RA79.PageCover

namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra PageCover

theorem catalogHalfOrInfiniteColumns {X : Type*} {N : AtomicNetwork ra79 X}
    (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    (∃ x y a b, HalfGraph R x y a b) ∨ InfiniteColumns R := by
  let : Nonempty X := ⟨root⟩
  dsimp only
  by_cases h : ∃ x y a b, HalfGraph (sound.repOfNetwork sat) x y a b
  · exact .inl h
  push Not at h
  exact .inr (infiniteColumns h)

end RACatalog.S0N2.RA79
