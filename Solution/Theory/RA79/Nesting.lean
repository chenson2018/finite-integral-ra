/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Directions
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Infinite red triangles and half-graphs in 79₈₃

Nesting gives an infinite sequence of disjoint red triangles. A vertex of
an earlier part is red to every vertex of every later part at an equal or
larger index. For smaller indices each pair of parts has a constant label.
If the three parts do not form a complete tripartite graph, one pair
therefore gives an infinite half-graph. The diagonals of the half-graph
need pairwise disjoint sets of blue midpoints in one direction.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X)

/-- The two triangular regions of the comparison table have constant labels.
The label on and above the diagonal is red. -/
def RedTriangleTable (x y : ℕ → X) :=
  ∃ a b : ℕ, Red a ∧ 0 < b ∧ b < 5 ∧
    (∀ i j, i ≤ j → M.L (x i) (y j) = a) ∧
    ∀ i j, j < i → M.L (x i) (y j) = b

theorem RedTriangleTable.upper {M : code.Rep X} {p q : ℕ → X}
    (u : RedTriangleTable M p q) (i j) (h : i ≤ j) : Red (M.L (p i) (q j)) := by
  obtain ⟨_,_,d,_,_,e,_⟩ := u
  rwa [e _ _ h]

/-- A red half-graph with both blue chains and both cross labels fixed. -/
structure HalfGraph (x y : ℕ → X) (a b : ℕ) : Prop where
  left : BlueChain M x
  right : BlueChain M y
  red : Red a
  blue : b = 3 ∨ b = 4
  early : ∀ i j, i ≤ j → M.L (x i) (y j) = a
  late : ∀ i j, j < i → M.L (x i) (y j) = b

/-- All three infinite parts are fixed in the original base. -/
def InfiniteTriangles :=
  ∃ (x y z : ℕ → X) (a : ℕ), BlueChain M x ∧ BlueChain M y ∧ BlueChain M z ∧ Red a ∧
    ∀ i j, M.L (x i) (y j) = a ∧ M.L (y i) (z j) = a ∧ M.L (z i) (x j) = a

private theorem rows {A T : X → Prop} (r : Rich M A) (sub : ∀ x, T x → A x)
    (inf : Set.Infinite {x | T x}) (s : RichIn M T A) (E : Finset X) :
    ∃ p : ℕ → Fin 3 → X, (∀ i u, p i u ∉ E) ∧ (∀ i, T (p i 0) ∧ A (p i 1)) ∧
      ∀ i j, i < j → (∀ u v, p i u ≠ p j v) ∧
        Red (M.L (p i 0) (p j 1)) ∧ Red (M.L (p i 0) (p j 2)) ∧ Red (M.L (p i 1) (p j 2)) := by
  classical
  let good (p : Fin 3 → X) := (∀ u, p u ∉ E) ∧ T (p 0) ∧ A (p 1)
  let earlier (p q : Fin 3 → X) := (∀ u v, p u ≠ q v) ∧
    Red (M.L (p 0) (q 1)) ∧ Red (M.L (p 0) (q 2)) ∧ Red (M.L (p 1) (q 2))
  have more (F : Finset (Fin 3 → X)) (h : ∀ p ∈ F, good p) :
      ∃ q, good q ∧ ∀ p ∈ F, earlier p q := by
    let G := E ∪ F.biUnion (fun p ↦ Finset.univ.image p)
    obtain ⟨x,tx,ox⟩ := inf.exists_notMem_finset G
    obtain ⟨y,oy,ay,hy⟩ := s G
    obtain ⟨z,oz,hz⟩ := r G
    let q (v : Fin 3) := if v = 0 then x else if v = 1 then y else z
    have out (v : Fin 3) : q v ∉ G := by
      have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact ox
      · exact oy
      · exact oz
    refine ⟨q,⟨fun v e ↦ out v (Finset.mem_union_left _ e),tx,ay⟩,fun p hp ↦ ?_⟩
    have mem (u) : p u ∈ G := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨p,hp,Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩)
    exact ⟨fun u v e ↦ out v (e ▸ mem u),hy _ (mem 0) (h p hp).2.1,
      hz _ (mem 0) (sub _ (h p hp).2.1),hz _ (mem 1) (h p hp).2.2⟩
  obtain ⟨p,g,f⟩ := exists_seq_of_forall_finset_exists good earlier more
  exact ⟨p,fun i ↦ (g i).1,fun i ↦ (g i).2,f⟩

private theorem constantBlue (x : ℕ → X) (a : Fin 5) (nz : 0 < a.val)
    (same : ∀ i j, i < j → M.L (x i) (x j) = a.val) : BlueChain M x := by
  refine ⟨a.val,?_,same⟩
  have nr : ¬ Red a.val := by
    intro r
    exact comparable M r (same 0 1 (by decide)) (same 0 2 (by decide))
      (by rw [same 1 2 (by decide)]; exact r)
  unfold Red at nr
  omega

/-- Keep the first two parts inside the specified sets. The whole diagram
can avoid any prescribed finite set. -/
theorem nestedTables {A T : X → Prop} (r : Rich M A) (sub : ∀ x, T x → A x)
    (inf : Set.Infinite {x | T x}) (s : RichIn M T A) (E : Finset X) :
    ∃ x y z : ℕ → X, (∀ i, T (x i) ∧ A (y i) ∧ x i ∉ E ∧ y i ∉ E ∧ z i ∉ E) ∧
      BlueChain M x ∧ BlueChain M y ∧ BlueChain M z ∧
      RedTriangleTable M x y ∧ RedTriangleTable M x z ∧ RedTriangleTable M y z := by
  classical
  obtain ⟨p,out,inside,sep⟩ := rows M r sub inf s E
  let c (i j : ℕ) (u v : Fin 3) : Fin 5 := ⟨M.L (p i u) (p j v),M.lt _ _⟩
  obtain ⟨g,d,inc,hom⟩ := thin c
  have eq (i j) (lt : i < j) (u v) : M.L (p (g i) u) (p (g j) v) = (d u v).val :=
    congrArg (fun f ↦ (f u v).val) (hom i j lt)
  have nz (u v) : 0 < (d u v).val := Nat.pos_of_ne_zero fun e ↦
    (sep _ _ (inc (show 0 < 1 by decide))).1 u v
      ((M.eq_zero_iff _ _).mp ((eq 0 1 (by decide) u v).trans e))
  let q (u : Fin 3) (i : ℕ) := p (g (3*i+u.val)) u
  have blue (u) : BlueChain M (q u) := constantBlue M _ _ (nz u u)
    (fun i j lt ↦ eq _ _ (by omega) u u)
  have table (u v : Fin 3) (uv : u < v)
      (red : ∀ i j, i < j → Red (M.L (p i u) (p j v))) :
      RedTriangleTable M (q u) (q v) := by
    have small : (d v u).val < code.k := (d v u).isLt
    have bound : code.conv (d v u).val < 5 := sound.lawful.conv_lt small
    have back (i j : ℕ) (lt : j < i) :
        M.L (q u i) (q v j) = code.conv (d v u).val := by
      rw [M.L_conv sound.lawful (q v j) (q u i)]
      exact congrArg code.conv (eq _ _ (by omega) v u)
    refine ⟨_,_,?_,?_,bound,fun i j ij ↦ eq _ _ (by omega) u v,back⟩
    · rw [← eq 0 1 (by decide)]
      exact red _ _ (inc (by decide))
    · rw [← back 1 0 (by decide)]
      exact Nat.pos_of_ne_zero fun e ↦
        (sep _ _ (inc (show 3*0 + v.val < 3*1 + u.val by omega))).1 v u
          ((M.eq_zero_iff _ _).mp e).symm
  exact ⟨q 0,q 1,q 2,fun i ↦ ⟨(inside _).1,(inside _).2,out _ _,out _ _,out _ _⟩,
    blue _,blue _,blue _,table _ _ (by decide) (fun i j h ↦ (sep i j h).2.1),
    table _ _ (by decide) (fun i j h ↦ (sep i j h).2.2.1),
    table _ _ (by decide) (fun i j h ↦ (sep i j h).2.2.2)⟩

theorem splitTable {x y : ℕ → X} (bx : BlueChain M x) (by' : BlueChain M y)
    (t : RedTriangleTable M x y) :
    (∀ i j, Red (M.L (x i) (y j))) ∨ ∃ a b, HalfGraph M x y a b := by
  obtain ⟨a,b,red,pos,lt,early,late⟩ := t
  by_cases rb : Red b
  · left
    intro i j
    rcases le_or_gt i j with h | h
    · rwa [early i j h]
    · rwa [late i j h]
  · exact .inr ⟨a,b,bx,by',red,by unfold Red at rb; omega,early,late⟩

private theorem allThree {x y z : ℕ → X} (bx : BlueChain M x) (by' : BlueChain M y)
    (bz : BlueChain M z) (xy : ∀ i j, Red (M.L (x i) (y j)))
    (xz : ∀ i j, Red (M.L (x i) (z j))) (yz : ∀ i j, Red (M.L (y i) (z j))) :
    InfiniteTriangles M := by
  have cycle {p q t : X} (a : Red (M.L p q)) (b : Red (M.L p t)) (c : Red (M.L q t)) :
      M.L q t = M.L p q ∧ M.L t p = M.L p q := by
    rcases a with e | e
    · rw [e]
      exact redTriangle M e b c
    · have f : M.L q p = 1 := by rw [M.L_conv sound.lawful p q,e]; rfl
      obtain ⟨pt,tq⟩ := redTriangle M f c b
      rw [M.L_conv sound.lawful t q,M.L_conv sound.lawful p t,tq,pt,e]
      exact ⟨rfl,rfl⟩
  have atTri (i j k) := cycle (xy i j) (xz i k) (yz j k)
  have eq (i j) : M.L (x i) (y j) = M.L (x 0) (y 0) := by
    rw [← (atTri i j 0).1,(atTri 0 j 0).1,← (atTri 0 j 0).2,(atTri 0 0 0).2]
  exact ⟨x,y,z,_,bx,by',bz,xy 0 0,fun i j ↦
    ⟨eq i j,((atTri 0 i j).1).trans (eq 0 i),((atTri j 0 i).2).trans (eq j 0)⟩⟩

/-- An infinite half-graph with common pages on finite prefixes or on
infinite tails. The three chains avoid the specified finite set. -/
def HalfGraphPages (E : Finset X) :=
  ∃ (x y z : ℕ → X) (a b : ℕ), HalfGraph M x y a b ∧ BlueChain M z ∧
    (∀ i, x i ∉ E ∧ y i ∉ E ∧ z i ∉ E) ∧
    ((∀ i j, i ≤ j → Page M (x i) (y i) (z j)) ∨
     ((∀ i j, Red (M.L (x i) (z j))) ∧
       ∀ i j, j ≤ i → Page M (x i) (y i) (z j)))

/-- With no infinite complete tripartite subgraph, a single third chain
supplies either a tail of common pages for every finite selection, or a
growing initial segment of common pages for every infinite tail. In the
second case the third chain is completely red to the first. -/
theorem nestedOrHalf (nest : Nested M) (E : Finset X) :
    InfiniteTriangles M ∨ HalfGraphPages M E := by
  obtain ⟨A,T,r,sub,inf,s⟩ := nest
  obtain ⟨x,y,z,t,bx,by',bz,xy,xz,yz⟩ := nestedTables M r sub inf s E
  have out (i) : x i ∉ E ∧ y i ∉ E ∧ z i ∉ E := (t i).2.2
  rcases splitTable M bx by' xy with full | ⟨a,b,half⟩
  · rcases splitTable M bx bz xz with full' | ⟨a,b,half⟩
    · rcases splitTable M by' bz yz with full'' | ⟨a,b,half⟩
      · exact .inl (allThree M bx by' bz full full' full'')
      · have all (i j) := reverseRed M (full j i)
        exact .inr ⟨y,z,x,a,b,half,bx,
          fun i ↦ ⟨(out i).2.1,(out i).2.2,(out i).1⟩,
          .inr ⟨all,fun i j _ ↦ ⟨all i j,reverseRed M (full' j i)⟩⟩⟩
    · exact .inr ⟨x,z,y,a,b,half,by',
        fun i ↦ ⟨(out i).1,(out i).2.2,(out i).2.1⟩,
        .inr ⟨full,fun i j ji ↦ ⟨full i j,reverseRed M (yz.upper j i ji)⟩⟩⟩
  · exact .inr ⟨x,y,z,a,b,half,bz,out,
      .inl fun i j ij ↦ ⟨xz.upper i j ij,yz.upper i j ij⟩⟩

theorem chainInjective {x : ℕ → X} (b : BlueChain M x) : Function.Injective x := by
  obtain ⟨d,blue,h⟩ := b
  have ne (i j) (lt : i < j) : x i ≠ x j := by
    intro e
    have := h i j lt
    rw [e,M.L_self] at this
    omega
  intro i j e
  exact le_antisymm (le_of_not_gt fun g ↦ ne _ _ g e.symm) (le_of_not_gt fun g ↦ ne _ _ g e)

open Filter in
/-- For the converse only the upper triangular entries matter. -/
theorem nestedOfChains {x y z : ℕ → X} (bx : BlueChain M x) (by' : BlueChain M y)
    (bz : BlueChain M z) (xy : ∀ i j, i ≤ j → Red (M.L (x i) (y j)))
    (xz : ∀ i j, i ≤ j → Red (M.L (x i) (z j)))
    (yz : ∀ i j, i ≤ j → Red (M.L (y i) (z j))) : Nested M := by
  classical
  let A := Set.range x ∪ Set.range y
  have pick (p : ℕ → X) (bp : BlueChain M p) (S : Set X)
      (ev : ∀ u ∈ S, ∀ᶠ j in atTop, Red (M.L u (p j))) (F : Finset X) :
      ∃ j, p j ∉ F ∧ ∀ u ∈ F, u ∈ S → Red (M.L u (p j)) := by
    have fresh (u : X) : ∀ᶠ j in atTop, p j ≠ u := by
      by_cases h : u ∈ Set.range p
      · obtain ⟨i,rfl⟩ := h
        exact (eventually_gt_atTop i).mono fun _ e ↦ (chainInjective M bp).ne e.ne'
      · exact Eventually.of_forall fun j e ↦ h ⟨j,e⟩
    have hit (u : X) : ∀ᶠ j in atTop, u ∈ S → Red (M.L u (p j)) := by
      by_cases h : u ∈ S
      · exact (ev u h).mono fun _ e _ ↦ e
      · exact Eventually.of_forall fun _ e ↦ (h e).elim
    obtain ⟨j,f,h⟩ := (((eventually_all_finset F).mpr (fun u _ ↦ fresh u)).and
      ((eventually_all_finset F).mpr (fun u _ ↦ hit u))).exists
    exact ⟨j,fun e ↦ f _ e rfl,h⟩
  refine ⟨(· ∈ A),(· ∈ Set.range x),?_,fun _ h ↦ .inl h,
    Set.infinite_range_of_injective (chainInjective M bx),?_⟩
  · intro F
    obtain ⟨j,f,h⟩ := pick z bz A (by
      rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact (eventually_ge_atTop i).mono (xz i)
      · exact (eventually_ge_atTop i).mono (yz i)) F
    exact ⟨_,f,h⟩
  · intro F
    obtain ⟨j,f,h⟩ := pick y by' (Set.range x) (by
      rintro _ ⟨i,rfl⟩
      exact (eventually_ge_atTop i).mono (xy i)) F
    exact ⟨_,f,.inr ⟨j,rfl⟩,h⟩

theorem nestedIffTables :
    Nested M ↔ ∃ x y z : ℕ → X, BlueChain M x ∧ BlueChain M y ∧ BlueChain M z ∧
      RedTriangleTable M x y ∧ RedTriangleTable M x z ∧ RedTriangleTable M y z := by
  constructor
  · rintro ⟨A,T,r,sub,inf,s⟩
    obtain ⟨x,y,z,_,h⟩ := nestedTables M r sub inf s ∅
    exact ⟨x,y,z,h⟩
  · rintro ⟨x,y,z,bx,by',bz,xy,xz,yz⟩
    exact nestedOfChains M bx by' bz xy.upper xz.upper yz.upper

/-- When the unsigned red relation has no infinite half-graph, nesting is
equivalent to a fixed complete tripartite graph with all three parts infinite. -/
theorem nestedIffTriangles (none : ∀ x y a b, ¬ HalfGraph M x y a b) :
    Nested M ↔ InfiniteTriangles M := by
  constructor
  · intro n
    apply (nestedOrHalf M n ∅).resolve_right
    rintro ⟨x,y,z,a,b,h,_⟩
    exact none x y a b h
  · rintro ⟨x,y,z,a,bx,by',bz,red,e⟩
    exact nestedOfChains M bx by' bz (fun i j _ ↦ ((e i j).1).symm ▸ red)
      (fun i j _ ↦ reverseRed M (((e j i).2.2).symm ▸ red))
      (fun i j _ ↦ ((e i j).2.1).symm ▸ red)

namespace HalfGraph

variable {M} {x y : ℕ → X} {a b : ℕ} (h : HalfGraph M x y a b)
include h

theorem redIff (i j : ℕ) : Red (M.L (x i) (y j)) ↔ i ≤ j := by
  constructor
  · intro r
    by_contra! lt
    rw [h.late _ _ lt] at r
    have := h.blue
    unfold Red at r
    omega
  · intro le
    rw [h.early _ _ le]
    exact h.red

/-- The blue two-step relation in the opposite direction defines the same
order as the red relation. -/
theorem midpointIff (i j : ℕ) :
    (∃ w, M.L (y j) w = b ∧ M.L w (x i) = b) ↔ i ≤ j := by
  constructor
  · rintro ⟨w,yw,wx⟩
    by_contra! lt
    have xy := h.late _ _ lt
    have nr : ¬ Red (M.L (x i) (y j)) := fun r ↦ lt.not_ge ((h.redIff i j).mp r)
    have nr' := mt (reverseRed M (x := y j) (y := x i)) nr
    have := flip M h.blue (step M h.blue yw wx nr')
    have := h.blue
    omega
  · exact fun le ↦ middle M h.blue (reverseRed M ((h.redIff i j).mpr le))

/-- Any single midpoint serves only intervals that pairwise overlap. -/
theorem intersect {i j k l : ℕ} {w : X} (yw : M.L (y j) w = b) (wx : M.L w (x i) = b)
    (yw' : M.L (y l) w = b) (wx' : M.L w (x k) = b) :
    i ≤ l ∧ k ≤ j :=
  ⟨(h.midpointIff i l).mp ⟨w,yw',wx⟩,(h.midpointIff k j).mp ⟨w,yw,wx'⟩⟩

theorem uniqueIndex {i j : ℕ} {w : X} (yw : M.L (y i) w = b) (wx : M.L w (x i) = b)
    (yw' : M.L (y j) w = b) (wx' : M.L w (x j) = b) : i = j :=
  le_antisymm (h.intersect yw wx yw' wx').1 (h.intersect yw wx yw' wx').2

/-- No midpoint in this direction belongs to either of the original chains. -/
theorem outside {i j : ℕ} {w : X} (yw : M.L (y j) w = b) (wx : M.L w (x i) = b) :
    w ∉ Set.range x ∪ Set.range y := by
  have never (k l) : M.L (y l) (x k) ≠ b := by
    intro e
    have t := flip M h.blue e
    have := h.blue
    rcases le_or_gt k l with u | u
    · rw [h.early _ _ u] at t
      have r := h.red
      unfold Red at r
      omega
    · rw [h.late _ _ u] at t
      omega
  rintro (⟨k,rfl⟩ | ⟨k,rfl⟩)
  · exact never k j yw
  · exact never i k wx

/-- A forward blue comparison between two diagonal midpoints forces red
edges from each midpoint to the opposite endpoint of the other pair. -/
theorem crossing {i j : ℕ} (lt : i < j) {u v : X}
    (yu : M.L (y i) u = b) (vx : M.L v (x j) = b) (uv : M.L u v = b) :
    Red (M.L u (x j)) ∧ Red (M.L (y i) v) :=
  ⟨diagonal M h.blue uv vx (h.late _ _ lt) yu,
    diagonal M h.blue yu uv vx (h.late _ _ lt)⟩

/-- The diagonal midpoints can be thinned to a third blue chain. If their
order agrees with the blue cross label, both families of crossings are red. -/
theorem midpointChain :
    ∃ (g : ℕ → ℕ) (w : ℕ → X), StrictMono g ∧ BlueChain M w ∧
      (∀ i, M.L (y (g i)) (w i) = b ∧ M.L (w i) (x (g i)) = b) ∧
      ((∀ i j, i < j → M.L (w j) (w i) = b) ∨
       (∀ i j, i < j → M.L (w i) (w j) = b ∧ Red (M.L (w i) (x (g j))) ∧
         Red (M.L (y (g i)) (w j)))) := by
  choose p yp px using fun i ↦ (h.midpointIff i i).mpr le_rfl
  obtain ⟨g,d,inc,hom⟩ := thin fun i j ↦ (⟨M.L (p i) (p j),M.lt _ _⟩ : Fin 5)
  let w (i) := p (g i)
  have eq (i j) (lt : i < j) : M.L (w i) (w j) = d.val :=
    congrArg Fin.val (hom _ _ lt)
  have pos : 0 < d.val := by
    apply Nat.pos_of_ne_zero
    intro e
    have same : p (g 0) = p (g 1) := (M.eq_zero_iff _ _).mp ((eq 0 1 (by decide)).trans e)
    exact (inc (show 0 < 1 by decide)).ne
      (h.uniqueIndex (yp (g 0)) (px _) (same.symm ▸ yp (g 1)) (same.symm ▸ px (g 1)))
  have bw := constantBlue M w d pos eq
  refine ⟨g,w,inc,bw,fun i ↦ ⟨yp _,px _⟩,?_⟩
  by_cases e : d.val = b
  · right
    intro i j ij
    have uv := (eq i j ij).trans e
    exact ⟨uv,h.crossing (inc ij) (yp _) (px _) uv⟩
  · left
    obtain ⟨c,bc,t⟩ := bw
    have diff : c ≠ b := fun u ↦ e (((eq 0 1 (by decide)).symm.trans (t 0 1 (by decide))).trans u)
    intro i j ij
    rw [flip M bc (t i j ij)]
    have := h.blue
    omega

end HalfGraph

/-- Each member of w distinguishes a pair on x by opposite red signs.
Earlier members see both ends of every later pair identically. -/
def Splitters (x w : ℕ → X) :=
  BlueChain M w ∧ ∃ g h : ℕ → ℕ,
    (∀ i, g i < h i ∧ M.L (x (g i)) (w i) = 1 ∧ M.L (w i) (x (h i)) = 1) ∧
    ∀ i j, i < j → h i < g j ∧ M.L (w i) (x (g j)) = M.L (w i) (x (h j))

theorem BlueChain.splitters {M : code.Rep X} {x : ℕ → X} (bx : BlueChain M x)
    (E : Finset X) : ∃ w, Splitters M x w ∧ ∀ i, w i ∉ E := by
  classical
  let good (p : X × ℕ × ℕ) := p.1 ∉ E ∧ p.2.1 < p.2.2 ∧
    M.L (x p.2.1) p.1 = 1 ∧ M.L p.1 (x p.2.2) = 1
  let rel (p q : X × ℕ × ℕ) := p.1 ≠ q.1 ∧ p.2.2 < q.2.1 ∧
    M.L p.1 (x q.2.1) = M.L p.1 (x q.2.2)
  have more (F : Finset (X × ℕ × ℕ)) (_ : ∀ p ∈ F, good p) :
      ∃ q, good q ∧ ∀ p ∈ F, rel p q := by
    let G := E ∪ F.image Prod.fst
    let n := F.sup (fun p ↦ p.2.2)
    let c (i : ℕ) (u : ↥G) : Fin 5 := ⟨M.L u (x (n+1+i)),M.lt _ _⟩
    have pair : ∃ i j, i < j ∧ c i = c j := by
      obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite c
      rcases ne.lt_or_gt with lt | gt
      · exact ⟨i,j,lt,e⟩
      · exact ⟨j,i,gt,e.symm⟩
    obtain ⟨i,j,lt,e⟩ := pair
    let a := n+1+i
    let b := n+1+j
    have ab : a < b := by dsimp [a,b]; omega
    have same (u : X) (hu : u ∈ G) : M.L u (x a) = M.L u (x b) :=
      congrArg (fun f ↦ (f ⟨u,hu⟩).val) e
    obtain ⟨d,blue,t⟩ := bx
    have legal : code.cyc 1 1 (M.L (x a) (x b)) = true := by
      rw [t _ _ ab]
      rcases blue with rfl | rfl <;> decide
    obtain ⟨v,l,r⟩ := M.wit _ _ 1 1 (by decide) (by decide) legal
    have out : v ∉ G := by
      intro hv
      have := same v hv
      rw [M.L_conv sound.lawful (x a) v,l,r] at this
      contradiction
    refine ⟨(v,a,b),⟨fun h ↦ out (Finset.mem_union_left _ h),ab,l,r⟩,fun p hp ↦ ?_⟩
    have mem : p.1 ∈ G := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    have bound : p.2.2 ≤ n := Finset.le_sup (f := fun p ↦ p.2.2) hp
    exact ⟨fun h ↦ out ((show p.1 = v from h) ▸ mem),
      lt_of_le_of_lt bound (show n < a by dsimp [a]; omega),same _ mem⟩
  obtain ⟨p,h,f⟩ := exists_seq_of_forall_finset_exists good rel more
  obtain ⟨g,d,inc,hom⟩ := thin fun i j ↦ (⟨M.L (p i).1 (p j).1,M.lt _ _⟩ : Fin 5)
  let w (i) := (p (g i)).1
  have eq (i j) (lt : i < j) : M.L (w i) (w j) = d.val :=
    congrArg Fin.val (hom _ _ lt)
  have pos := Nat.pos_of_ne_zero (show d.val ≠ 0 from fun e ↦
    (f _ _ (inc (show 0 < 1 by decide))).1
      ((M.eq_zero_iff _ _).mp ((eq 0 1 (by decide)).trans e)))
  exact ⟨w,⟨constantBlue M w d pos eq,fun i ↦ (p (g i)).2.1,fun i ↦ (p (g i)).2.2,
    fun i ↦ (h (g i)).2,fun i j ij ↦ (f _ _ (inc ij)).2⟩,fun i ↦ (h (g i)).1⟩

/-- A splitter is blue to every common same-sign red neighbour of the
two points it distinguishes. -/
theorem Splitters.blue {M : code.Rep X} {x w : ℕ → X} (s : Splitters M x w)
    {v : X} {a : ℕ} (ra : Red a) (same : ∀ i, M.L (x i) v = a) (j : ℕ) :
    M.L (w j) v = 3 ∨ M.L (w j) v = 4 := by
  obtain ⟨_,g,h,t,_⟩ := s
  obtain ⟨_,l,r⟩ := t j
  have nr : ¬ Red (M.L (w j) v) := by
    rcases ra with rfl | rfl
    · exact comparable M (.inl rfl) l (same _)
    · have e : M.L v (x (h j)) = 1 := by
        rw [M.L_conv sound.lawful (x (h j)) v,same]; rfl
      exact sameRed M (.inl r) (r.trans e.symm)
  have nz : M.L (w j) v ≠ 0 := by
    intro e
    have eq := (M.eq_zero_iff _ _).mp e
    subst v
    have u := same (g j)
    have v := same (h j)
    rw [M.L_conv sound.lawful (w j) (x (h j)),r] at v
    change 2 = a at v
    omega
  have bound : M.L (w j) v < 5 := M.lt _ _
  unfold Red at nr
  omega

/-- For each of the three infinite parts there is a separate chain of
splitters. Each such chain sees the other two parts entirely in blue.
The three splitter chains can avoid any prescribed finite set. -/
theorem InfiniteTriangles.splitters {M : code.Rep X} (t : InfiniteTriangles M) (E : Finset X) :
    ∃ (x y z u v w : ℕ → X) (a : ℕ), BlueChain M x ∧ BlueChain M y ∧ BlueChain M z ∧ Red a ∧
      (∀ i j, M.L (x i) (y j) = a ∧ M.L (y i) (z j) = a ∧ M.L (z i) (x j) = a) ∧
      Splitters M x u ∧ Splitters M y v ∧ Splitters M z w ∧
      (∀ i, u i ∉ E ∧ v i ∉ E ∧ w i ∉ E) ∧
      ∀ i j, ¬ Red (M.L (u i) (y j)) ∧ ¬ Red (M.L (u i) (z j)) ∧
        ¬ Red (M.L (v i) (z j)) ∧ ¬ Red (M.L (v i) (x j)) ∧
        ¬ Red (M.L (w i) (x j)) ∧ ¬ Red (M.L (w i) (y j)) := by
  obtain ⟨x,y,z,a,bx,by',bz,ra,h⟩ := t
  obtain ⟨u,su,ou⟩ := bx.splitters E
  obtain ⟨v,sv,ov⟩ := by'.splitters E
  obtain ⟨w,sw,ow⟩ := bz.splitters E
  have miss {p q : ℕ → X} (s : Splitters M p q) (r : X)
      (adj : (∀ k, M.L (p k) r = a) ∨ (∀ k, M.L r (p k) = a)) (i : ℕ) :
      ¬ Red (M.L (q i) r) := by
    have b : M.L (q i) r = 3 ∨ M.L (q i) r = 4 := by
      rcases adj with f | f
      · exact s.blue ra f i
      · apply s.blue (a := code.conv a) _ _ i
        · rcases ra with rfl | rfl
          · exact .inr rfl
          · exact .inl rfl
        · intro k
          rw [M.L_conv sound.lawful r (p k),f]
    unfold Red
    omega
  exact ⟨x,y,z,u,v,w,a,bx,by',bz,ra,h,su,sv,sw,fun i ↦ ⟨ou i,ov i,ow i⟩,fun i j ↦
    ⟨miss su _ (.inl fun k ↦ (h k j).1) i,miss su _ (.inr fun k ↦ (h j k).2.2) i,
     miss sv _ (.inl fun k ↦ (h k j).2.1) i,miss sv _ (.inr fun k ↦ (h j k).1) i,
     miss sw _ (.inl fun k ↦ (h k j).2.2) i,miss sw _ (.inr fun k ↦ (h j k).2.1) i⟩⟩

/-- A trichotomy in the original saturated network. The alternatives may
overlap. All three configurations use fixed infinite chains. -/
theorem catalogNesting {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    InfiniteTriangles R ∨ (∀ E, HalfGraphPages R E) ∨ ∀ E, OrderedBooks R E := by
  classical
  rcases catalogRectangleOrMatching sat root with n | m
  · by_cases t : InfiniteTriangles (sound.repOfNetwork sat)
    · exact .inl t
    · exact .inr (.inl fun E ↦ (nestedOrHalf _ n E).resolve_left t)
  · exact .inr (.inr m)

end RACatalog.S0N2.RA79
