/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Building
public import Solution.Theory.RA79.Extremes
public import Solution.Theory.RA79.Deletion

/-! # A blue matching or a finite test across opposite extreme sets

If the blue relation contains no infinite identity submatrix, the
red support of any sufficiently high point on the entire low set is
determined by its red contacts on a fixed finite test.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion
variable {X : Type*} {M : code.Rep X}

/-- These blue edges form an infinite clique in the incompatibility
graph of Building. Only the forward label is tested on the cross pairs. -/
def BlueClique (M : code.Rep X) : Prop :=
  ∃ p q : ℕ → X, ∀ i j, M.L (p i) (q j) = 3 ↔ i = j

namespace BlueClique
private theorem make (p q : ℕ → X) (yes : ∀ i, M.L (p i) (q i) = 3)
    (no : ∀ i j, i < j → M.L (p i) (q j) ≠ 3 ∧ M.L (p j) (q i) ≠ 3) : BlueClique M := by
  refine ⟨p,q,fun i j ↦ ⟨fun h ↦ ?_,fun e ↦ e ▸ yes i⟩⟩
  rcases lt_trichotomy i j with l|l|l
  · exact ((no i j l).1 h).elim
  · exact l
  exact ((no j i l).2 h).elim

private theorem notHigh {t h : X} (e : Red (M.L t h) ∨ M.L t h = 3) :
    M.L h t ≠ 3 := by
  intro a
  have r := flip M (.inl rfl) a
  unfold Red at e
  omega

/-- A red and a blue pair sharing a low endpoint. -/
private structure Row (M : code.Rep X) where
  l : X
  h : X
  k : X
  red : Red (M.L l h)
  blue : M.L l k = 3

private def After (l h k t : X) (M : code.Rep X) : Prop :=
  (Red (M.L t l) ∨ M.L t l = 4) ∧ (Red (M.L t h) ∨ M.L t h = 3) ∧
  (Red (M.L t k) ∨ M.L t k = 3) ∧ (Red (M.L t h) ↔ Red (M.L t k))

private def Rows (r : ℕ → Row M) (w : X → X → X) : Prop :=
  ∀ i j, i < j → ∀ t, t = (r i).l ∨ t = (r i).k ∨
    (∃ a b, a ≤ i ∧ b ≤ i ∧ (t = w (r a).h (r b).l ∨ t = w (r a).k (r b).l)) →
      After (r j).l (r j).h (r j).k t M

private theorem conflict (r : ℕ → Row M) (w : X → X → X)
    (path : ∀ h l, Red (M.L l h) → M.L h (w h l) = 3 ∧ M.L (w h l) l = 3)
    (seq : Rows r w) : BlueClique M := by
  classical
  let c (i j : ℕ) := (decide (Red (M.L (r i).l (r j).k)),
    decide (Red (M.L (r j).l (r i).k)))
  obtain ⟨g,⟨a,b⟩,inc,col⟩ := thin c
  have f (i j) (lt : i < j) : Red (M.L (r (g i)).l (r (g j)).k) ↔ a = true := by
    rw [← show decide (Red (M.L (r (g i)).l (r (g j)).k)) = a from congrArg Prod.fst (col i j lt)]
    exact decide_eq_true_iff.symm
  have d (i j) (lt : i < j) : Red (M.L (r (g j)).l (r (g i)).k) ↔ b = true := by
    rw [← show decide (Red (M.L (r (g j)).l (r (g i)).k)) = b from congrArg Prod.snd (col i j lt)]
    exact decide_eq_true_iff.symm
  -- In this case the second legs of the returns form the clique.
  by_cases left : a = true
  case neg =>
    have p (i : ℕ) := path _ _ (r (g i)).red
    apply make (fun i ↦ w (r (g i)).h (r (g i)).l) (fun i ↦ (r (g i)).l) (fun i ↦ (p i).2)
    intro i j lt
    have high := seq _ _ (inc lt) _ (.inl rfl)
    have before := high.2.1.resolve_left (mt (high.2.2.2.mp) (mt (f i j lt).mp left))
    have low := (seq _ _ (inc lt) _
      (.inr (.inr ⟨_,_,le_rfl,le_rfl,Or.inl rfl⟩))).1
    exact ⟨fun e ↦ by unfold Red at low; omega,fun e ↦ tri (.inl rfl) before (p j).1 e⟩
  by_cases right : b = true
  · apply make (fun i ↦ (r (g i)).l) (fun i ↦ (r (g i)).k) (fun i ↦ (r (g i)).blue)
    intro i j lt
    have u := (f i j lt).mpr left
    have v := (d i j lt).mpr right
    unfold Red at u v
    omega
  -- Stagger the samples. The first legs of these new returns form the clique.
  let h (i : ℕ) := (r (g (2*i+1))).k
  let l (i : ℕ) := (r (g (2*i))).l
  have p (i : ℕ) := path (h i) (l i) ((f _ _ (by omega)).mpr left)
  apply make h (fun i ↦ w (h i) (l i)) (fun i ↦ (p i).1)
  intro i j lt
  have aij : 2*i+1 < 2*j := by omega
  have q := (seq _ _ (inc aij) _ (.inr (.inl rfl))).1
  have e : M.L (l j) (h i) = 3 := by
    apply flip M (.inr rfl)
    exact q.resolve_left fun s ↦ right ((d _ _ aij).mp (reverseRed M s))
  exact ⟨fun z ↦ tri (.inl rfl) e z (p j).2,
    notHigh (seq _ _ (inc (show 2*i+1 < 2*j+1 by omega)) _
      (.inr (.inr ⟨_,_,le_rfl,inc.monotone (by omega),.inr rfl⟩))).2.2.1⟩


private theorem build (w : X → X → X)
    (bad : ∀ F : Finset X, ∃ r : Row M, ∀ t ∈ F, After r.l r.h r.k t M) :
    ∃ r : ℕ → Row M, Rows r w := by
  classical
  choose pick spec using bad
  let add (F : Finset X) := insert (pick F).l (insert (pick F).h (insert (pick F).k F))
  let more (F : Finset X) := add F ∪ (add F).biUnion fun h ↦ (add F).image (w h)
  let f : ℕ → Finset X := Nat.rec ∅ (fun _ F ↦ more F)
  have step (i : ℕ) : add (f i) ⊆ f (i+1) := Finset.subset_union_left
  have mono : Monotone f := monotone_nat_of_le_succ fun i ↦
    (show f i ⊆ add (f i) by unfold add; grind).trans (step i)
  have sub {i j : ℕ} (le : i ≤ j) : add (f i) ⊆ add (f j) := by
    rcases le.eq_or_lt with e|l
    · rw [e]
    exact ((step i).trans (mono l)).trans (by unfold add; grind)
  refine ⟨fun i ↦ pick (f i),?_⟩
  intro i j lt t h
  apply spec
  apply mono (show i+1 ≤ j from lt)
  rcases h with rfl|rfl|⟨a,b,ai,bi,eq⟩
  · exact step i (by simp [add])
  · exact step i (by simp [add])
  apply Finset.mem_union_right
  rcases eq with rfl|rfl <;>
    exact Finset.mem_biUnion.mpr ⟨_,sub ai (by simp [add]),
      Finset.mem_image_of_mem _ (sub bi (by simp [add]))⟩

end BlueClique

/-- On two opposite extreme sets the cross colour is determined by
a finite list of red tests at the high endpoint. This is a one-way
implication on memberships, so equal answers suffice for equality. -/
structure MixedTest (M : code.Rep X) (F : Finset X) : Prop where
  order : ∀ l h, Extreme M F 4 l → Extreme M F 3 h →
    Red (M.L l h) ∨ M.L l h = 3
  uniform : ∀ l h k, Extreme M F 4 l → Extreme M F 3 h → Extreme M F 3 k →
    (∀ t ∈ F, Red (M.L t h) ↔ Red (M.L t k)) → Red (M.L l h) → Red (M.L l k)

open BlueClique in
theorem mixedTest [Nonempty X] (no : ¬ BlueClique M) : ∃ F, MixedTest M F := by
  classical
  obtain ⟨E,order⟩ := extremeOrder M
  have paths (h l : X) : ∃ w, Red (M.L l h) → M.L h w = 3 ∧ M.L w l = 3 := by
    by_cases r : Red (M.L l h)
    · obtain ⟨w,p⟩ := middle M (.inl rfl) (reverseRed M r)
      exact ⟨w,fun _ ↦ p⟩
    exact ⟨h,fun x ↦ (r x).elim⟩
  choose w path using paths
  by_contra! none
  apply no
  suffices bad : ∀ F : Finset X, ∃ r : Row M, ∀ t ∈ F, After r.l r.h r.k t M by
    obtain ⟨r,seq⟩ := build w bad
    exact conflict r w path seq
  intro F
  have ord (l h) (lo : Extreme M (E ∪ F) 4 l) (hi : Extreme M (E ∪ F) 3 h) :=
    order l h (fun x m ↦ lo x (Finset.mem_union_left _ m))
      (fun x m ↦ hi x (Finset.mem_union_left _ m))
  have fail := mt (MixedTest.mk ord) (none (E ∪ F))
  push Not at fail
  obtain ⟨l,h,k,lo,hi,hk,agree,red,miss⟩ := fail
  refine ⟨⟨l,h,k,red,(ord _ _ lo hk).resolve_left miss⟩,fun x m ↦ ?_⟩
  have a := Finset.mem_union_right E m
  exact ⟨lo x a,hi x a,hk x a,agree x a⟩


namespace MixedTest
variable {F : Finset X}

/-- The row of a high point lists its red contacts in the low set. -/
def row (M : code.Rep X) (F : Finset X) (h : X) : Set X :=
  {l | Extreme M F 4 l ∧ Red (M.L l h)}

def column (M : code.Rep X) (F : Finset X) (l : X) : Set X :=
  {h | Extreme M F 3 h ∧ Red (M.L l h)}

theorem finiteRows (t : MixedTest M F) :
    Set.Finite (row M F '' {h | Extreme M F 3 h}) := by
  classical
  let key (h : X) : F → Bool := fun x ↦ decide (Red (M.L x.val h))
  have chooseRow (s : F → Bool) : ∃ r : Set X, ∀ h, Extreme M F 3 h → key h = s →
      row M F h = r := by
    by_cases a : ∃ k, Extreme M F 3 k ∧ key k = s
    · obtain ⟨k,hk,eq⟩ := a
      refine ⟨row M F k,fun h hh e ↦ ?_⟩
      have same (x : X) (m : x ∈ F) : Red (M.L x h) ↔ Red (M.L x k) := by
        simpa [key] using congrFun (e.trans eq.symm) ⟨x,m⟩
      exact Set.ext fun l ↦ ⟨fun a ↦ ⟨a.1,t.uniform l h k a.1 hh hk same a.2⟩,
        fun a ↦ ⟨a.1,t.uniform l k h a.1 hk hh (fun x m ↦ (same x m).symm) a.2⟩⟩
    exact ⟨∅,fun h hh e ↦ (a ⟨h,hh,e⟩).elim⟩
  choose R spec using chooseRow
  apply (Set.finite_range R).subset
  rintro _ ⟨h,hh,rfl⟩
  exact ⟨_,(spec _ h hh rfl).symm⟩

theorem finiteColumns (t : MixedTest M F) :
    Set.Finite (column M F '' {l | Extreme M F 4 l}) := by
  classical
  let S := row M F '' {h | Extreme M F 3 h}
  have : Finite S := t.finiteRows
  let C (s : Set S) : Set X := {h | ∃ e : Extreme M F 3 h, (⟨_,h,e,rfl⟩ : S) ∈ s}
  apply (Set.finite_range C).subset
  rintro _ ⟨l,hl,rfl⟩
  refine ⟨{r | l ∈ r.val},Set.ext fun h ↦ ?_⟩
  exact ⟨fun ⟨e,u⟩ ↦ ⟨e,u.2⟩,fun a ↦ ⟨a.1,hl,a.2⟩⟩

/-- At a red pair, a low contact of the same sign at the first
endpoint is always missed by the second endpoint. -/
theorem rowNotSubset {h k : X} (r : Red (M.L h k)) :
    ¬ row M F h ⊆ row M F k := by
  obtain ⟨l,e,lo⟩ := extreme M r (.inr rfl) h F
  intro le
  have v : Red (M.L l h) := reverseRed M (e.symm ▸ r)
  exact comparable M r rfl e (reverseRed M (le (show l ∈ row M F h from ⟨lo,v⟩)).2)

theorem columnNotSubset {l m : X} (r : Red (M.L l m)) :
    ¬ column M F l ⊆ column M F m := by
  obtain ⟨h,e,hi⟩ := extreme M r (.inl rfl) l F
  intro le
  exact comparable M r rfl e (le (show h ∈ column M F l from ⟨hi,e.symm ▸ r⟩)).2

end MixedTest

end RACatalog.S0N2.RA79
