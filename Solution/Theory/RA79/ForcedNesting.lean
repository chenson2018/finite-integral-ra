/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.WallSides
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Every nonempty saturated network of 79₈₃ has nested common neighbourhoods

Use two further cuts to put almost all of the original wall in both
a lower class A and an upper class B. The positions of their walls
give returns with the low point in A, the high point in B and the
middle point in their union. Each of the three classes of the limiting
return then sees the original wall only finitely, a contradiction.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra Filter

variable {X : Type*} {M : code.Rep X}

/-- A finite obstruction to a common red neighbour outside one block. -/
theorem beyondBlock [Nonempty X] {B : X → Prop} (b : Block M B) (E : Finset X) :
    ∃ F : Finset X, ∀ z, ∃ x ∈ F, x ∉ E ∧ ¬ B x ∧ ¬ Red (M.L x z) := by
  classical
  by_contra! fail
  choose z t using fail
  have m : Block M (fun x ↦ x ∉ E ∧ ¬ B x) := by
    apply limitBlock M (f := atTop) z
    rintro x ⟨o,a⟩
    exact (eventually_ge_atTop {x}).mono fun F s ↦ t F x (s (by simp)) o a
  exact noCofiniteCover M E (fun x o ↦ or_iff_not_imp_left.mpr (fun h ↦ ⟨o,h⟩)) b m

/-- A return over every finite test cannot stay in two rich sets
whose intersection is infinite unless there is nesting. -/
theorem nestingOfReturns [Nonempty X] {A B : X → Prop} (a : Rich M A) (b : Rich M B)
    (inf : Set.Infinite {x | A x ∧ B x})
    (supply : ∀ F : Finset X, ∃ l h w, Return M F l h w ∧ A l ∧ B h ∧ (A w ∨ B w)) :
    Nested M := by
  classical
  by_contra n
  choose l h w ret ll hh ww using supply
  obtain ⟨R,hit⟩ := frameOfReturns M l h w ret
  have r : RichIn M R.forward.L A := by
    intro F
    obtain ⟨D,s,e⟩ := hit F
    refine ⟨l D,?_,ll D,fun x m v ↦ ((ret D).sides (s m)).1 ((e _ m).trans v)⟩
    intro m
    have := (ret D).low _ (s m)
    rw [M.L_self] at this
    unfold Red at this
    omega
  have t : RichIn M R.forward.H B := by
    intro F
    obtain ⟨D,s,e⟩ := hit F
    refine ⟨h D,?_,hh D,fun x m v ↦ ((ret D).sides (s m)).2 ((e _ m).trans v)⟩
    intro m
    have := (ret D).high _ (s m)
    rw [M.L_self] at this
    unfold Red at this
    omega
  have v : RichIn M R.W (fun x ↦ A x ∨ B x) := by
    intro F
    obtain ⟨D,s,e⟩ := hit F
    refine ⟨w D,?_,ww D,fun x m v ↦ by rw [e x m]; exact R.fw _ v⟩
    intro m
    have := (ret D).high _ (s m)
    rw [flip M (.inl rfl) (ret D).up] at this
    unfold Red at this
    omega
  have f : Set.Finite {x | A x ∧ B x ∧ R.W x} := by
    have emp : Set.Finite {x | (A x ∨ B x) ∧ ¬ (A x ∨ B x)} :=
      Set.finite_empty.subset fun _ z ↦ z.2 z.1
    rcases v.split emp with g|g
    · have u := g.avoid (C := A) (Set.finite_empty.subset fun _ z ↦ z.2 z.1.2)
      exact (overlap M n a u).subset fun _ z ↦ ⟨z.1,z.2.2⟩
    have u := g.avoid (C := B) (Set.finite_empty.subset fun _ z ↦ z.2 z.1.2)
    exact (overlap M n b u).subset fun _ z ↦ z.2
  apply inf
  apply ((overlap M n a r).union ((overlap M n b t).union f)).subset
  rintro x ⟨ax,bx⟩
  rcases R.forward.cover x with k|k|k
  · exact .inl ⟨ax,k⟩
  · exact .inr (.inl ⟨bx,k⟩)
  exact .inr (.inr ⟨ax,bx,k⟩)

namespace Frame

variable (P Q S : Frame M) (n : ¬ Nested M)
    (lo : AlmostIn P.W Q.forward.L) (hi : AlmostIn P.W S.forward.H)
    (left : AlmostIn Q.W P.forward.L) (right : AlmostIn S.W P.forward.H)

include n lo left right in
theorem lowBetween [Nonempty X] (F : Finset X) :
    ∃ l, Q.forward.L l ∧ P.forward.H l ∧ ∀ x ∈ F, Red (M.L x l) ∨ M.L x l = 4 := by
  classical
  obtain ⟨E,test⟩ := beyondBlock P.forward.high lo.toFinset
  obtain ⟨_,_,get⟩ := S.lowLeavesOfNoNested n
  obtain ⟨l,w,_,low⟩ := get (F ∪ E ∪ (left.union right).toFinset)
  have out : l ∉ (left.union right).toFinset := by
    intro m
    have := low l (by simp [m])
    rw [M.L_self] at this
    unfold Red at this
    omega
  have ph : P.forward.H l := by
    by_contra k
    exact out ((left.union right).mem_toFinset.mpr (.inr ⟨w,k⟩))
  have nq : ¬ Q.W l := by
    intro z
    apply out
    exact (left.union right).mem_toFinset.mpr (.inl ⟨z,fun a ↦ by
      change P.f l = 3 at a
      change P.f l = 4 at ph
      omega⟩)
  refine ⟨l,(Q.forward.cover l).resolve_right (not_or.mpr ⟨?_,nq⟩),ph,
    fun x m ↦ low x (by simp [m])⟩
  intro qh
  obtain ⟨x,m,o,p,nr⟩ := test l
  have lx := flip M (.inr rfl) ((low x (by simp [m])).resolve_left nr)
  have wx := ((P.forward.cover x).resolve_left (fun pl ↦ P.forward.cut _ _ ph pl lx)).resolve_left p
  exact o (lo.mem_toFinset.mpr ⟨wx,fun ql ↦ Q.forward.cut _ _ qh ql lx⟩)

include n hi left right in
theorem highBetween [Nonempty X] (F : Finset X) :
    ∃ h, S.forward.H h ∧ P.forward.L h ∧ ∀ x ∈ F, Red (M.L x h) ∨ M.L x h = 3 := by
  classical
  obtain ⟨E,test⟩ := beyondBlock P.forward.low hi.toFinset
  obtain ⟨_,_,get⟩ := Q.highLeavesOfNoNested n
  obtain ⟨h,w,_,high⟩ := get (F ∪ E ∪ (left.union right).toFinset)
  have out : h ∉ (left.union right).toFinset := by
    intro m
    have := high h (by simp [m])
    rw [M.L_self] at this
    unfold Red at this
    omega
  have pl : P.forward.L h := by
    by_contra k
    exact out ((left.union right).mem_toFinset.mpr (.inl ⟨w,k⟩))
  have ns : ¬ S.W h := by
    intro z
    apply out
    exact (left.union right).mem_toFinset.mpr (.inr ⟨z,fun a ↦ by
      change P.f h = 4 at a
      change P.f h = 3 at pl
      omega⟩)
  refine ⟨h,((S.forward.cover h).resolve_left ?_).resolve_right ns,pl,
    fun x m ↦ high x (by simp [m])⟩
  intro sl
  obtain ⟨x,m,o,p,nr⟩ := test h
  have xh := (high x (by simp [m])).resolve_left nr
  have wx := ((P.forward.cover x).resolve_left p).resolve_left (fun u ↦ P.forward.cut _ _ u pl xh)
  exact o (hi.mem_toFinset.mpr ⟨wx,fun sh ↦ S.forward.cut _ _ sh sl xh⟩)

include n lo hi left right in
theorem impossibleOrder [Nonempty X] : False := by
  classical
  have both : Set.Infinite {x | Q.forward.L x ∧ S.forward.H x} := by
    intro fin
    apply infiniteSeparator M P.forward.cover P.forward.low P.forward.high P.forward.cut
    apply (fin.union (lo.union hi)).subset
    intro x w
    by_cases a : Q.forward.L x
    · by_cases b : S.forward.H x
      · exact .inl ⟨a,b⟩
      exact .inr (.inr ⟨w,b⟩)
    exact .inr (.inl ⟨w,a⟩)
  apply n
  refine nestingOfReturns (Q.colourRich (.inl rfl)) (S.colourRich (.inr rfl)) both ?_
  intro F
  obtain ⟨l,ql,pl,low⟩ := P.lowBetween Q S n lo left right F
  obtain ⟨h,sh,ph,high⟩ := P.highBetween Q S n hi left right
    (insert l (F ∪ (left.union right).toFinset))
  have r := (high l (by simp)).resolve_right (P.forward.cut l h pl ph)
  obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) (reverseRed M r)
  refine ⟨l,h,w,⟨r,hw,wl,low,fun x e ↦ high x (by simp [e])⟩,ql,sh,?_⟩
  by_contra! bad
  have q := ((Q.forward.cover w).resolve_left bad.1).resolve_left
    (fun t ↦ Q.forward.cut _ _ t ql wl)
  have s := ((S.forward.cover w).resolve_left (fun t ↦ S.forward.cut _ _ sh t hw))
    |>.resolve_left bad.2
  have m : w ∈ (left.union right).toFinset := by
    apply (left.union right).mem_toFinset.mpr
    by_cases g : P.forward.L w
    · exact .inr ⟨s,fun a ↦ by
        change P.f w = 3 at g
        change P.f w = 4 at a
        omega⟩
    exact .inl ⟨q,g⟩
  have := high w (by simp [m])
  rw [flip M (.inl rfl) hw] at this
  unfold Red at this
  omega

include n in
theorem noLargeWall [Nonempty X] (many : (Centres M P.W).Infinite) : False := by
  obtain ⟨Q,q⟩ := P.belowWallOfNoNested n
  obtain ⟨S,_,E,e⟩ := P.aboveWallOfNoNested n
  have l : AlmostIn P.W Q.forward.L := by
    apply (q.wh.union q.ww).subset
    rintro x ⟨w,t⟩
    exact ((Q.forward.cover x).resolve_left t).imp (And.intro w) (And.intro w)
  have h : AlmostIn P.W S.forward.H :=
    E.finite_toSet.subset fun x m ↦ Classical.byContradiction fun o ↦ m.2 (e x m.1 o)
  obtain ⟨a,b⟩ := P.orderedWalls Q S n many l h
  exact P.impossibleOrder Q S n l h a b

end Frame

/-- Every representation admits nested common red neighbourhoods. -/
theorem forcedNesting (M : code.Rep X) [Nonempty X] : Nested M := by
  by_contra n
  obtain ⟨P,_⟩ := avoidSign M (Classical.arbitrary X) (.inl rfl)
  by_cases f : (Centres M P.W).Finite
  · obtain ⟨Q,_,many⟩ := P.otherCentres n f
    exact Q.noLargeWall n many
  exact P.noLargeWall n f

theorem catalogForcedNesting {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    Nested (sound.repOfNetwork sat) := by
  have : Nonempty X := ⟨root⟩
  exact forcedNesting _

end RACatalog.S0N2.RA79
