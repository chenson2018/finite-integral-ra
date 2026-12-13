/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SevenRows

/-! # The three pairs forced by a minimal support when there are seven -/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd.SevenRows
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal EndColumn Finset
variable {X : Type*} {M : code.Rep X} {b : ℕ}

open Classical in
private theorem sizes {I : Type*} [Fintype I] (n : Fintype.card I = 7)
    {g : I} {A B C : Finset I} (a : A.card ≤ 2) (b : B.card ≤ 2) (c : C.card ≤ 2)
    (cov : ∀ i, i = g ∨ i ∈ A ∨ i ∈ B ∨ i ∈ C) :
    A.card = 2 ∧ B.card = 2 ∧ C.card = 2 ∧ g ∉ A ∪ (B ∪ C) ∧
      Disjoint A (B ∪ C) ∧ Disjoint B C := by
  have all : (univ : Finset I) ⊆ insert g (A ∪ (B ∪ C)) := by
    intro i _
    simpa only [mem_insert,mem_union] using cov i
  have t := card_le_card all
  rw [card_univ,n] at t
  have u := card_insert_le g (A ∪ (B ∪ C))
  have v := card_union_add_card_inter A (B ∪ C)
  have w := card_union_add_card_inter B C
  refine ⟨by omega,by omega,by omega,fun h ↦ ?_,?_,?_⟩
  · rw [card_insert_of_mem h] at t
    omega
  · exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

variable [Fintype (Index M b)]

def small (i : Index M b) := ∀ j : Index M b, j.val ≤ i.val → j = i

noncomputable section

open Classical in
def row (H : Probe M) (b : ℕ) [Fintype (Index M b)] : Finset (Index M b) :=
  univ.filter fun j ↦ Red (H.L (pick j))

def edge (i j : Index M b) := j ∈ row (pick i) b

theorem rowTypical (H : Probe M) :
    ∀ᶠ n in U X, ∀ j : Index M b, j ∈ row H b ↔ j.val (H.val n) := by
  have one (j : Index M b) : ∀ᶠ n in U X, j ∈ row H b ↔ j.val (H.val n) := by
    simp only [row,mem_filter,mem_univ,true_and,← picked j]
    exact ((tests (pick j)).observes H).mono fun _ h ↦ h.symm
  simpa only [mem_univ,forall_const] using
    (eventually_all_finset (univ : Finset (Index M b))).mpr fun j _ ↦ one j

theorem subsetEdge {i j : Index M b} (sub : i.val ≤ j.val) :
    ∀ t, edge t i → edge t j := by
  intro t ti
  obtain ⟨_,h⟩ := (rowTypical (b := b) (pick t)).exists
  exact (h j).mpr (sub _ ((h i).mp ti))

variable (k : Blue b) (no : ¬ FixedAnchor M b)
include k no

theorem two (H : Probe M) : (row H b).card ≤ 2 := by
  classical
  obtain ⟨i,h⟩ := (rowTypical (b := b) H).exists
  have inj : Function.Injective (fun i : Index M b ↦ (pick i).support) :=
    fun _ _ e ↦ UnsignedEnd.ext e
  refine (card_le_card ?_).trans (fixedAtMostTwo k no far inj (H.val i))
  intro j m
  exact mem_filter.mpr ⟨mem_univ _,(picked j).symm ▸ (h j).mp m⟩


variable (n : Fintype.card (Index M b) = 7) {g : Index M b}
include n

/-- At a minimal index take one sample u. Representatives of the two
targets at u suffice for the entire second step. -/
theorem partition (m : small g) :
    ∃ a b' : Index M b, Pair edge g a b' ∧
      ∀ i, i = g ∨ edge g i ∨ edge a i ∨ edge b' i := by
  classical
  have one (i : Index M b) : ∀ᶠ j in U X, i = g ∨
      ∃ p, i.val p ∧ M.L p ((pick g).val j) = b := by
    by_cases sub : i.val ≤ g.val
    · exact Eventually.of_forall fun _ ↦ .inl (m i sub)
    have diff : ∃ p, i.val p ∧ ¬ g.val p := by
      by_contra! f
      exact sub fun p ↦ f p
    obtain ⟨p,ip,gp⟩ := diff
    rw [← picked g] at gp
    exact (((far g) {p}).and (neg gp)).mono fun j h ↦ .inr
      ⟨p,ip,(h.1 _ (Finset.mem_singleton_self _)).resolve_left h.2⟩
  obtain ⟨j,typ,t⟩ := ((rowTypical (b := b) (pick g)).and
    ((eventually_all_finset (univ : Finset (Index M b))).mpr fun i _ ↦ one i)).exists
  let u := (pick g).val j
  have cover {P Q : Probe M} (fp : Far P b) (fq : Far Q b)
      (ep : col P u = 1) (eq : col Q u = 2) :
      ∀ i, i = g ∨ edge g i ∨ i ∈ row P b ∨ i ∈ row Q b := by
    intro i
    rcases t i (mem_univ _) with rfl|⟨p,ip,pu⟩
    · exact .inl rfl
    refine .inr (or_iff_not_imp_left.mpr fun miss ↦ ?_)
    have mu : ¬ i.val u := mt (typ i).mpr miss
    rw [← picked i] at ip mu
    rcases tailAbove k (far i) ip pu mu with l|l
    · exact .inl (mem_filter.mpr ⟨mem_univ _,(coversTail_iff k (.inl rfl)).mp l P fp ep⟩)
    exact .inr (mem_filter.mpr ⟨mem_univ _,(coversTail_iff k (.inr rfl)).mp l Q fq eq⟩)
  obtain ⟨P,fp,ep⟩ := extremeProbe (M := M) k (.inl rfl) u
  obtain ⟨Q,fq,eq⟩ := extremeProbe (M := M) k (.inr rfl) u
  have card := (sizes n (two k no (pick g)) (two k no P) (two k no Q)
    (cover fp fq ep eq)).1
  obtain ⟨a,d,ne,ad⟩ := card_eq_two.mp card
  have pair : Pair edge g a d := by
    refine ⟨ne,?_,?_,?_⟩ <;> simp [edge,ad]
  have ra : Red (col (pick a) u) := redAtIndex ((typ a).mp pair.left)
  have rd : Red (col (pick d) u) := redAtIndex ((typ d).mp pair.right)
  have diff : col (pick a) u ≠ col (pick d) u := fun e ↦ ne
    (UnsignedEnd.ext (fixedUnique k no (far _) (far _) u ra rfl e.symm))
  rcases ra with l|l
  · exact ⟨a,d,pair,cover (far a) (far d) l (by unfold Red at rd; omega)⟩
  exact ⟨d,a,pair.swap,cover (far d) (far a) (by unfold Red at rd; omega) l⟩


theorem splitAt {a d : Index M b} (m : small g) (p : Pair edge g a d) :
    Split edge g a d ∧ (row (pick a) b).card = 2 ∧ (row (pick d) b).card = 2 := by
  classical
  obtain ⟨i,j,q,cov⟩ := partition k no n m
  have order : (i = a ∧ j = d) ∨ (i = d ∧ j = a) := by
    have ne := q.ne
    have t := p.only i q.left
    have z := p.only j q.right
    grind
  have all (x) : x = g ∨ edge g x ∨ edge a x ∨ edge d x := by
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact cov _
    exact (cov x).imp_right (Or.imp_right Or.symm)
  obtain ⟨_,ca,cd,miss,h,l⟩ := sizes n (two k no (pick g)) (two k no (pick a))
    (two k no (pick d)) all
  refine ⟨⟨?_,?_,fun x t ↦ disjoint_left.mp l t,all⟩,ca,cd⟩
  · intro x gx xg
    apply miss
    apply mem_union_right
    rcases p.only _ gx with rfl|rfl
    · exact mem_union_left _ xg
    exact mem_union_right _ xg
  intro x y gx gy xy
  apply disjoint_left.mp h gy
  rcases p.only _ gx with rfl|rfl
  · exact mem_union_left _ xy
  exact mem_union_right _ xy

omit k no n [Fintype (Index M b)] in
theorem beneath [Finite (Index M b)] (x : Index M b) :
    ∃ y : Index M b, small y ∧ y.val ≤ x.val := by
  classical
  let := Fintype.ofFinite (Index M b)
  let F := univ.filter (fun y : Index M b ↦ y.val ≤ x.val)
  have t : x ∈ F := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  obtain ⟨_,m,minimal⟩ := (F.image Subtype.val).exists_minimal
    ((show F.Nonempty from ⟨x,t⟩).image _)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp m
  have sub : y.val ≤ x.val := (mem_filter.mp hy).2
  refine ⟨y,fun z zy ↦ Subtype.ext (le_antisymm zy (minimal ?_ zy)),sub⟩
  exact mem_image_of_mem Subtype.val (show z ∈ F from
    mem_filter.mpr ⟨mem_univ _,le_trans zy sub⟩)

omit n [Fintype (Index M b)] in
private theorem oneParent [Finite (Index M b)] [Nonempty X] {x y z : Index M b} (xy : x.val ≤ y.val)
    (xz : x.val ≤ z.val) (ny : x ≠ y) (nz : x ≠ z) : y = z := by
  classical
  let := Fintype.ofFinite (Index M b)
  obtain ⟨H,_,hit⟩ := incoming k (far x)
  have hx : x ∈ row H b := mem_filter.mpr ⟨mem_univ _,hit⟩
  obtain ⟨i,t⟩ := (rowTypical (b := b) H).exists
  have hy := (t y).mpr (xy _ ((t x).mp hx))
  have hz := (t z).mpr (xz _ ((t x).mp hx))
  by_contra yz
  have sub : ({x,y,z} : Finset (Index M b)) ⊆ row H b := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  have c := (card_le_card sub).trans (two k no H)
  rw [card_insert_of_notMem (by simp [ny,nz]),card_pair yz] at c
  contradiction


variable [Nonempty X]

omit n in
private theorem reachesSmall {j a d : Index M b} (pair : Pair edge j a d)
    (closed : ∀ i l : Index M b, l ≠ g → l.val ≤ i.val → edge j i → edge j l) :
    small a ∨ small d := by
  by_contra! bad
  obtain ⟨r,mr,ra⟩ := beneath a
  obtain ⟨s,ms,sd⟩ := beneath d
  have nr : r ≠ a := fun e ↦ bad.1 (e ▸ mr)
  have ns : s ≠ d := fun e ↦ bad.2 (e ▸ ms)
  have rg : r = g := by
    by_contra ne
    have e := (pair.only _ (closed _ _ ne ra pair.left)).resolve_left nr
    exact bad.2 (e ▸ mr)
  have sg : s = g := by
    by_contra ne
    have e := (pair.only _ (closed _ _ ne sd pair.right)).resolve_right ns
    exact bad.1 (e ▸ ms)
  subst r s
  exact pair.ne (oneParent k no ra sd nr ns)

private theorem startAt (m : small g) :
    ∃ a d, Pair edge g a d ∧ small a := by
  obtain ⟨a,d,p,_⟩ := partition k no n m
  have s := (splitAt k no n m p).1
  have good : small a ∨ small d := by
    apply reachesSmall k no (g := g) p
    intro i l ne sub gi
    rcases (s.cover l).resolve_left ne with gl|al|dl
    · exact gl
    · exact (s.skip _ _ p.left gi (subsetEdge sub a al)).elim
    exact (s.skip _ _ p.right gi (subsetEdge sub d dl)).elim
  exact good.elim (fun h ↦ ⟨a,d,p,h⟩) (fun h ↦ ⟨d,a,p.swap,h⟩)

private theorem nextAt {a : Index M b} (m : small g) (ga : edge g a) :
    ∃ x y, Pair edge a x y ∧ (small x ∨ small y) := by
  classical
  obtain ⟨i,j,p,_⟩ := partition k no n m
  obtain ⟨d,t⟩ : ∃ d, Pair edge g a d := by
    rcases p.only a ga with rfl|rfl
    · exact ⟨_,p⟩
    exact ⟨_,p.swap⟩
  obtain ⟨s,card,_⟩ := splitAt k no n m t
  obtain ⟨x,y,ne,e⟩ := card_eq_two.mp card
  have q : Pair edge a x y := by
    refine ⟨ne,?_,?_,?_⟩ <;> simp [edge,e]
  refine ⟨x,y,q,reachesSmall k no (g := g) q ?_⟩
  intro r l neq sub ar
  rcases (s.cover l).resolve_left neq with gl|al|dl
  · exact (s.skip _ _ ga (subsetEdge sub g gl) ar).elim
  · exact al
  exact (s.apart _ ar (subsetEdge sub d dl)).elim

theorem impossibleAtSeven : False := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨g,m,_⟩ := beneath (target (M := M) k (.inl rfl) x)
  apply Rules.impossible (R := edge (M := M) (b := b)) (m := small)
  refine ⟨⟨g,m⟩,?_,fun _ s ↦ startAt k no n s,
    fun _ _ _ h p ↦ (splitAt k no n h p).1,fun _ _ h e ↦ nextAt k no n h e⟩
  intro i bad
  obtain ⟨j,h,t⟩ := beneath i
  exact ⟨j,fun e ↦ bad (e ▸ h),subsetEdge t⟩

end
end RACatalog.S0N2.RA79.UnsignedEnd.SevenRows

namespace RACatalog.S0N2.RA79.UnsignedEnd
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ}

/-- At a single end, seven different supports already force one
ordinary anchor for the whole infinite two-colour chain. -/
theorem atMostSixAtEnd [Nonempty X] (k : Blue b) (no : ¬ FixedAnchor M b) :
    Nat.card (Index M b) ≤ 6 := by
  classical
  have bound := atMostSevenAtEnd k no
  by_contra! bad
  let := finiteOfNoFixed k no
  let := Fintype.ofFinite (Index M b)
  rw [Nat.card_eq_fintype_card] at bound bad
  exact SevenRows.impossibleAtSeven k no (by omega)

end RACatalog.S0N2.RA79.UnsignedEnd
