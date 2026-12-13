/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.ThinHalf
public import Solution.Theory.RA79.InfiniteOrHalf
public import Solution.Theory.RA79.Splitters
public import Solution.Theory.RA79.Chromatic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Splitters for every pair in an infinite part of 79₈₃

For each pair on a blue chain choose a red path of length two. Its
middle point is blue to every common neighbour of a fixed red sign.
After thinning, all middle points are independent in the red graph,
and their labels to third members of the chain depend only on the three
possible index orders.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra Filter

variable {X : Type*} {M : code.Rep X}

theorem thinTriple {Y : Type*} [Finite Y] (c : ℕ → ℕ → ℕ → Y) :
    ∃ (g : ℕ → ℕ) (d : Y), StrictMono g ∧
      ∀ i j k, i < j → j < k → c (g i) (g j) (g k) = d := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let u : Filter ℕ := U
  have : u.NeBot := inferInstanceAs (U : Filter ℕ).NeBot
  have stab (f : ℕ → Y) : ∃ y, ∀ᶠ n in u, f n = y :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun n ↦ ⟨f n,rfl⟩)
  choose pair ep using fun i j ↦ stab (c i j)
  choose one eo using fun i ↦ stab (pair i)
  obtain ⟨d,ed⟩ := stab one
  have more (s : Finset ℕ) : ∃ n, one n = d ∧
      ∀ i ∈ s, i < n ∧ pair i n = one i ∧ ∀ j ∈ s, c i j n = pair i j := by
    have e : ∀ᶠ n in u, ∀ i ∈ s, i < n ∧ pair i n = one i ∧ ∀ j ∈ s, c i j n = pair i j := by
      exact (eventually_all_finset s).mpr fun i _ ↦
        ((eventually_gt_atTop i).filter_mono (Ultrafilter.of_le _)).and
          ((eo i).and ((eventually_all_finset s).mpr fun j _ ↦ ep i j))
    exact (ed.and e).exists
  choose next spec using more
  let f : ℕ → Finset ℕ := Nat.rec ∅ (fun _ s ↦ insert (next s) s)
  let g (i : ℕ) := next (f i)
  have mono : Monotone f := monotone_nat_of_le_succ fun i ↦ Finset.subset_insert _ _
  have mem {i j} (lt : i < j) : g i ∈ f j :=
    mono (show i+1 ≤ j from lt) (Finset.mem_insert_self _ _)
  refine ⟨g,d,fun i j lt ↦ ((spec (f j)).2 _ (mem lt)).1,fun i j k ij jk ↦ ?_⟩
  exact (((spec (f k)).2 _ (mem (ij.trans jk))).2.2 _ (mem jk)).trans
    (((spec (f j)).2 _ (mem ij)).2.1.trans (spec (f i)).1)

/-- A vertex has a blue comparison with every common signed red neighbour
of the chain. -/
def ClearOf (M : code.Rep X) (x : ℕ → X) (t : X) :=
  ∀ u d, Red d → (∀ i, M.L (x i) u = d) → M.L t u = 3 ∨ M.L t u = 4

private theorem clearOfPath {x : ℕ → X} {t i j} (l : M.L (x i) t = 1)
    (r : M.L t (x j) = 1) : ClearOf M x t := by
  intro u d rd same
  have nr : ¬ Red (M.L t u) := by
    rcases rd with rfl | rfl
    · exact comparable M (.inl rfl) l (same _)
    · have eu : M.L u (x j) = 1 := by rw [M.L_conv sound.lawful (x j) u,same]; rfl
      exact sameRed M (.inl r) (r.trans eu.symm)
  have nz : M.L t u ≠ 0 := by
    intro e
    have eq := (M.eq_zero_iff _ _).mp e
    subst u
    have a := same i
    have b := same j
    rw [M.L_conv sound.lawful t (x j),r] at b
    change 2 = d at b
    omega
  have bound : M.L t u < 5 := M.lt _ _
  unfold Red at nr
  omega

/-- Every pair has a splitter. All splitters are mutually nonadjacent
and all comparisons to a third vertex are determined by three labels. -/
structure PairSplitters (M : code.Rep X) (x : ℕ → X) (t : ℕ → ℕ → X)
    (a b c : ℕ) : Prop where
  chain : BlueChain M x
  path : ∀ i j, i < j → M.L (x i) (t i j) = 1 ∧ M.L (t i j) (x j) = 1
  independent : ∀ i j k l, i < j → k < l → ¬ Red (M.L (t i j) (t k l))
  labels : ∀ i j k, i < j → j < k →
    M.L (x i) (t j k) = a ∧ M.L (x j) (t i k) = b ∧ M.L (x k) (t i j) = c

private theorem chainSub {x : ℕ → X} (bx : BlueChain M x)
    {g : ℕ → ℕ} (inc : StrictMono g) : BlueChain M (x ∘ g) := by
  obtain ⟨b,bb,m⟩ := bx
  exact ⟨_,bb,fun i j e ↦ m _ _ (inc e)⟩

theorem BlueChain.pairSplitters {x : ℕ → X} (bx : BlueChain M x) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ t a b c, PairSplitters M (x ∘ g) t a b c ∧
      ∀ i j, i < j → ClearOf M x (t i j) := by
  classical
  have : Nonempty X := ⟨x 0⟩
  have pick (i j : ℕ) : ∃ t, i < j → M.L (x i) t = 1 ∧ M.L t (x j) = 1 := by
    by_cases ij : i < j
    · have inj := chainInjective M bx
      obtain ⟨d,bd,e⟩ := bx
      obtain ⟨t,l,r⟩ := redPath M (.inl rfl) (fun eq ↦ (ne_of_lt ij) (inj eq))
        (show M.L (x i) (x j) ≠ 1 by rw [e _ _ ij]; omega)
      exact ⟨t,fun _ ↦ ⟨l,r⟩⟩
    exact ⟨x 0,fun lt ↦ (ij lt).elim⟩
  choose t path using pick
  obtain ⟨k,proper⟩ := six M
  obtain ⟨f,d,inc,col⟩ := thin fun i j ↦ k (t i j)
  let lab (i j l : ℕ) : Fin 5 := ⟨M.L (x (f i)) (t (f j) (f l)),M.lt _ _⟩
  obtain ⟨h,⟨a,b,c⟩,up,e⟩ := thinTriple fun i j l ↦ (lab i j l,lab j i l,lab l i j)
  let g := f ∘ h
  have ig : StrictMono g := inc.comp up
  refine ⟨g,ig,fun i j ↦ t (g i) (g j),a.val,b.val,c.val,
    ⟨chainSub bx ig,fun _ _ lt ↦ path _ _ (ig lt),?_,?_⟩,?_⟩
  · intro i j m n ij mn red
    exact proper _ _ red ((col _ _ (up ij)).trans (col _ _ (up mn)).symm)
  · intro i j l ij jl
    have same := e _ _ _ ij jl
    exact ⟨congrArg (fun v ↦ v.1.val) same,congrArg (fun v ↦ v.2.1.val) same,
      congrArg (fun v ↦ v.2.2.val) same⟩
  · intro i j lt
    have q := path _ _ (ig lt)
    exact clearOfPath q.1 q.2

private theorem constChain {x : ℕ → X} (inj : Function.Injective x) (a : Fin 5)
    (same : ∀ i j, i < j → M.L (x i) (x j) = a.val) : BlueChain M x := by
  refine ⟨a.val,?_,same⟩
  have nz : a.val ≠ 0 := fun e ↦ (by decide : (0 : ℕ) ≠ 1)
    (inj ((M.eq_zero_iff _ _).mp ((same 0 1 (by decide)).trans e)))
  have nr : ¬ Red a.val := by
    intro r
    exact comparable M r (same 0 1 (by decide)) (same 0 2 (by decide))
      (by rw [same 1 2 (by decide)]; exact r)
  unfold Red at nr
  omega

/-- A complete red biclique with its direction reversed along one matching.
The third chain completes the matching edges individually and has no
other contacts in the first two chains. -/
structure ReversedMatching (M : code.Rep X) (x t v : ℕ → X) (a : ℕ) : Prop where
  first : BlueChain M x
  second : BlueChain M t
  third : BlueChain M v
  red : Red a
  diagonal : ∀ i, M.L (x i) (t i) = a ∧ M.L (t i) (v i) = a ∧ M.L (v i) (x i) = a
  other : ∀ i j, i ≠ j → M.L (t j) (x i) = a ∧
    ¬ Red (M.L (v i) (x j)) ∧ ¬ Red (M.L (v i) (t j))

/-- Subdivide each edge of the countably infinite complete graph
once. The resulting graph is induced, with both edges oriented from
the earlier endpoint towards the later one. -/
structure Subdivision (M : code.Rep X) (x : ℕ → X) (t : ℕ → ℕ → X) : Prop where
  chain : BlueChain M x
  path : ∀ i j, i < j → M.L (x i) (t i j) = 1 ∧ M.L (t i j) (x j) = 1
  independent : ∀ i j k l, i < j → k < l → ¬ Red (M.L (t i j) (t k l))
  fresh : ∀ i j k, i < j → k ≠ i → k ≠ j → ¬ Red (M.L (x k) (t i j))

/-- A signed staircase with a further blue chain whose members
complete precisely the diagonal edges. -/
structure CompletedStaircase (M : code.Rep X) (x t v : ℕ → X) (a : ℕ) : Prop where
  base : Staircase M x t a
  third : BlueChain M v
  diagonal : ∀ i, M.L (t i) (v i) = a ∧ M.L (v i) (x i) = a
  other : ∀ i j, i ≠ j → ¬ Red (M.L (v i) (x j)) ∧ ¬ Red (M.L (v i) (t j))

private theorem chainIndependent {x : ℕ → X} (bx : BlueChain M x) (i j) :
    ¬ Red (M.L (x i) (x j)) := by
  obtain ⟨d,bd,e⟩ := bx
  rcases lt_trichotomy i j with lt|rfl|gt
  · rw [e _ _ lt]; unfold Red; omega
  · rw [M.L_self]; unfold Red; omega
  rw [flip M bd (e _ _ gt)]; unfold Red; omega

/-- In a staircase, an arbitrary completion of a diagonal edge misses
all later vertices in the first part and all earlier vertices in the
second. In the absence of half-graphs, thinning makes it miss all
other indices in both parts. -/
theorem Staircase.completed {x t : ℕ → X} {a} (s : Staircase M x t a)
    (none : ∀ x y a b, ¬ HalfGraph M x y a b) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ v, CompletedStaircase M (x ∘ f) (t ∘ f) v a := by
  have ra := s.red
  have pick (i) : ∃ v, M.L (t i) v = a ∧ M.L v (x i) = a := by
    apply redPath M ra
    · intro eq
      have h := s.earlier i i le_rfl
      rw [eq,M.L_self] at h
      unfold Red at ra
      omega
    rw [M.L_conv sound.lawful (x i) (t i),s.earlier _ _ le_rfl]
    rcases ra with rfl | rfl <;> decide
  choose v tv vx using pick
  have missX (i j) (lt : i < j) : ¬ Red (M.L (v i) (x j)) :=
    comparable M ra (tv i) (s.later j i lt)
  have missT (i j) (lt : i < j) : ¬ Red (M.L (v j) (t i)) :=
    sameRed M ((vx j).symm ▸ ra : Red (M.L (v j) (x j))) ((vx j).trans (s.later j i lt).symm)
  have neX (i j) : v i ≠ x j := by
    intro e
    apply chainIndependent s.left j i
    rw [← e,vx]; exact ra
  have neT (i j) : v i ≠ t j := by
    intro e
    apply chainIndependent s.right i j
    rw [← e,tv]; exact ra
  have inj : Function.Injective v := by
    have ne (i j) (lt : i < j) : v i ≠ v j := by
      intro e
      apply missX i j lt
      rw [e,vx]; exact ra
    exact fun i j e ↦ le_antisymm (le_of_not_gt fun lt ↦ ne _ _ lt e.symm)
      (le_of_not_gt fun lt ↦ ne _ _ lt e)
  let lab (i j) : Fin 5 := ⟨M.L i j,M.lt _ _⟩
  obtain ⟨f,⟨b,c,d,e,g⟩,up,r⟩ := thin fun i j ↦
    (lab (v i) (v j),lab (v i) (x j),lab (x i) (v j),lab (t i) (v j),lab (v i) (t j))
  have bv := constChain (inj.comp up.injective) b
    (fun _ _ lt ↦ congrArg (fun z ↦ z.1.val) (r _ _ lt))
  have bx := chainSub s.left up
  have bt := chainSub s.right up
  have C (i j) (lt : i < j) : M.L (v (f i)) (x (f j)) = c.val :=
    congrArg (fun z ↦ z.2.1.val) (r _ _ lt)
  have D (i j) (lt : i < j) : M.L (x (f i)) (v (f j)) = d.val :=
    congrArg (fun z ↦ z.2.2.1.val) (r _ _ lt)
  have E (i j) (lt : i < j) : M.L (t (f i)) (v (f j)) = e.val :=
    congrArg (fun z ↦ z.2.2.2.1.val) (r _ _ lt)
  have G (i j) (lt : i < j) : M.L (v (f i)) (t (f j)) = g.val :=
    congrArg (fun z ↦ z.2.2.2.2.val) (r _ _ lt)
  have pos {i j : X} {n : Fin 5} (neq : i ≠ j) (eq : M.L i j = n.val) : 0 < n.val :=
    Nat.pos_of_ne_zero fun h ↦ neq ((M.eq_zero_iff _ _).mp (eq.trans h))
  have lt : 0 < (1 : ℕ) := by decide
  have cd := halfGraphSymmetry none bv bx
    (pos (neX _ _) (C _ _ lt)) (pos (neX _ _).symm (D _ _ lt)) C D
  have eg := halfGraphSymmetry none bt bv
    (pos (neT _ _).symm (E _ _ lt)) (pos (neT _ _) (G _ _ lt)) E G
  have nd : ¬ Red d.val := fun h ↦ missX _ _ (up lt) ((C _ _ lt).symm ▸ cd.mpr h)
  have ng : ¬ Red g.val := fun h ↦ missT _ _ (up lt)
    (reverseRed M ((E _ _ lt).symm ▸ eg.mpr h : Red (M.L (t (f 0)) (v (f 1)))))
  refine ⟨f,up,v ∘ f,⟨bx,bt,ra,fun _ _ ij ↦ s.earlier _ _ (up.monotone ij),
    fun _ _ ji ↦ s.later _ _ (up ji)⟩,bv,fun i ↦ ⟨tv _,vx _⟩,?_⟩
  intro i j ne
  rcases lt_or_gt_of_ne ne with ij|ji
  · exact ⟨missX _ _ (up ij),fun h ↦ ng ((G _ _ ij) ▸ h)⟩
  exact ⟨fun h ↦ nd ((D _ _ ji) ▸ reverseRed M h),missT _ _ (up ji)⟩

/-- The additional chain or the subdivision vertices are simultaneously
blue to every common signed neighbour of the original chain. -/
def LocalPattern (M : code.Rep X) (x : ℕ → X) :=
  ∃ g : ℕ → ℕ, StrictMono g ∧
    ((∃ t, Subdivision M (x ∘ g) t ∧ ∀ i j, i < j → ClearOf M x (t i j)) ∨
     (∃ t v a, CompletedStaircase M (x ∘ g) t v a ∧ ∀ i, ClearOf M x (t i)) ∨
     (∃ t v a, ReversedMatching M (x ∘ g) t v a ∧ ∀ i, ClearOf M x (t i)))

variable {x : ℕ → X}

private theorem differentTable (none : ∀ x y a b, ¬ HalfGraph M x y a b)
    (bx : BlueChain M x) {g : ℕ → ℕ} (ig : StrictMono g)
    {y : ℕ → X} (out : ∀ i, ClearOf M x (y i))
    {a b : ℕ} (diff : a ≠ b) (some : Red a ∨ Red b)
    (early : ∀ i j, i ≤ j → M.L (x (g i)) (y j) = a)
    (late : ∀ i j, j < i → M.L (x (g i)) (y j) = b) :
    LocalPattern M x := by
  have inj : Function.Injective y := by
    have ne (i j) (lt : i < j) : y i ≠ y j := by
      intro eq
      have := late j i lt
      rw [eq,early j j le_rfl] at this
      exact diff this
    exact fun i j eq ↦ le_antisymm (le_of_not_gt (fun lt ↦ ne _ _ lt eq.symm))
      (le_of_not_gt (fun lt ↦ ne _ _ lt eq))
  obtain ⟨f,d,up,e⟩ := thin (fun i j ↦ (⟨M.L (y i) (y j),M.lt _ _⟩ : Fin 5))
  let s := x ∘ (g ∘ f)
  let t := y ∘ f
  have bs : BlueChain M s := chainSub bx (ig.comp up)
  have bt : BlueChain M t := constChain (inj.comp up.injective) d
    (fun _ _ lt ↦ congrArg Fin.val (e _ _ lt))
  have l (i j) (h : i ≤ j) : M.L (s i) (t j) = a := early _ _ (up.monotone h)
  have r (i j) (h : j < i) : M.L (s i) (t j) = b := late _ _ (up h)
  have ir := chainInjective M bs
  have ap : 0 < a := by
    by_contra! small
    have a0 := (M.eq_zero_iff _ _).mp ((l 0 1 (by decide)).trans (by omega))
    have a1 := (M.eq_zero_iff _ _).mp ((l 1 1 le_rfl).trans (by omega))
    exact (by decide : (0 : ℕ) ≠ 1) (ir (a0.trans a1.symm))
  have bp : 0 < b := by
    by_contra! small
    have b1 := (M.eq_zero_iff _ _).mp ((r 1 0 (by decide)).trans (by omega))
    have b2 := (M.eq_zero_iff _ _).mp ((r 2 0 (by decide)).trans (by omega))
    exact (by decide : (1 : ℕ) ≠ 2) (ir (b1.trans b2.symm))
  have ab : a < 5 := by rw [← l 0 0 le_rfl]; exact M.lt _ _
  have bb : b < 5 := by rw [← r 1 0 (by decide)]; exact M.lt _ _
  have ra : Red a := by
    by_contra na
    have rb := some.resolve_left na
    have blue : a = 3 ∨ a = 4 := by unfold Red at na; omega
    apply none t (s ∘ Nat.succ) (code.conv b) (7-a)
    have conv : Red (code.conv b) := by rcases rb with rfl | rfl <;> unfold Red <;> decide
    refine ⟨bt,chainSub bs (fun _ _ lt ↦ Nat.succ_lt_succ lt),conv,by omega,?_,?_⟩
    · intro i j ij
      rw [Function.comp_apply,M.L_conv sound.lawful (s j.succ) (t i),r _ _ (by omega)]
    · intro i j ij
      exact flip M blue (l _ _ ij)
  have rb : Red b := by
    by_contra nb
    exact none s t a b ⟨bs,bt,ra,by unfold Red at nb; omega,l,r⟩
  suffices step : Staircase M s t a by
    obtain ⟨k,inc,v,h⟩ := step.completed none
    exact ⟨(g ∘ f) ∘ k,(ig.comp up).comp inc,.inr (.inl ⟨t ∘ k,v,a,h,fun i ↦ out (f (k i))⟩)⟩
  refine ⟨bs,bt,ra,l,?_⟩
  intro i j ji
  rw [M.L_conv sound.lawful (s i) (t j),r i j ji]
  rcases rb with rfl | rfl <;> rcases ra with rfl | rfl <;> first | contradiction | rfl

private theorem reverseTable (bx : BlueChain M x) {g : ℕ → ℕ} (ig : StrictMono g)
    {t : ℕ → X} (out : ∀ i, ClearOf M x (t i)) {a} (ra : Red a)
    (diag : ∀ i, M.L (x (g i)) (t i) = a)
    (cross : ∀ i j, i ≠ j → M.L (t j) (x (g i)) = a) : LocalPattern M x := by
  have pick (i) : ∃ v, M.L (t i) v = a ∧ M.L v (x (g i)) = a := by
    apply redPath M ra
    · intro eq
      have := diag i
      rw [eq,M.L_self] at this
      unfold Red at ra
      omega
    rw [M.L_conv sound.lawful (x (g i)) (t i),diag]
    rcases ra with rfl | rfl <;> decide
  choose v left right using pick
  have miss (i j) (ij : i ≠ j) :
      ¬ Red (M.L (v i) (x (g j))) ∧ ¬ Red (M.L (v i) (t j)) :=
    ⟨comparable M ra (left i) (cross j i ij.symm),
      sameRed M ((right i).symm ▸ ra : Red (M.L (v i) (x (g i))))
        ((right i).trans (cross i j ij).symm)⟩
  have it : Function.Injective t := by
    intro i j eq
    by_contra ne
    exact (miss i j ne).2 (eq ▸ reverseRed M ((left i).symm ▸ ra : Red (M.L (t i) (v i))))
  have iv : Function.Injective v := by
    intro i j eq
    by_contra ne
    apply (miss i j ne).1
    rw [eq,right]
    exact ra
  obtain ⟨f,⟨b,c⟩,up,e⟩ := thin fun i j ↦
    ((⟨M.L (t i) (t j),M.lt _ _⟩ : Fin 5),(⟨M.L (v i) (v j),M.lt _ _⟩ : Fin 5))
  have bt := constChain (it.comp up.injective) b
    (fun _ _ lt ↦ congrArg (fun z ↦ z.1.val) (e _ _ lt))
  have bv := constChain (iv.comp up.injective) c
    (fun _ _ lt ↦ congrArg (fun z ↦ z.2.val) (e _ _ lt))
  exact ⟨g ∘ f,ig.comp up,.inr (.inr ⟨t ∘ f,v ∘ f,a,
    ⟨chainSub bx (ig.comp up),bt,bv,ra,fun i ↦ ⟨diag _,left _,right _⟩,fun _ _ ij ↦
      ⟨cross _ _ (up.injective.ne ij),miss _ _ (up.injective.ne ij)⟩⟩,fun i ↦ out (f i)⟩)⟩

private theorem equalTable (bx : BlueChain M x) {g : ℕ → ℕ} (ig : StrictMono g)
    {t : ℕ → ℕ → X} {a : ℕ} (r : PairSplitters M (x ∘ g) t a a a) (ra : Red a)
    (out : ∀ i j, i < j → ClearOf M x (t i j)) : LocalPattern M x := by
  let s (i : ℕ) := t (2*i) (2*i+1)
  have clear (i : ℕ) : ClearOf M x (s i) := out _ _ (by omega)
  have other (i j k : ℕ) (ij : i ≠ j) (ki : k = 2*i ∨ k = 2*i+1) :
      M.L (x (g k)) (s j) = a := by
    rcases lt_or_gt_of_ne ij with lt|gt
    · exact (r.labels k (2*j) (2*j+1) (by omega) (by omega)).1
    exact (r.labels (2*j) (2*j+1) k (by omega) (by omega)).2.2
  rcases ra with rfl | rfl
  · have up : StrictMono (fun i : ℕ ↦ 2*i+1) := by intro i j lt; dsimp; omega
    refine reverseTable bx (ig.comp up) clear (.inr rfl) ?_ ?_
    · intro i
      have h := (r.path (2*i) (2*i+1) (by omega)).2
      exact show M.L ((x ∘ g) (2*i+1)) (s i) = 2 by
        rw [M.L_conv sound.lawful (s i) ((x ∘ g) (2*i+1)),show M.L (s i) _ = 1 from h]; rfl
    intro i j ij
    change M.L (s j) (x (g (2*i+1))) = 2
    rw [M.L_conv sound.lawful (x (g (2*i+1))) (s j),other i j _ ij (.inr rfl)]; rfl
  have up : StrictMono (fun i : ℕ ↦ 2*i) := by intro i j lt; dsimp; omega
  refine reverseTable bx (ig.comp up) clear (.inl rfl)
    (fun i ↦ (r.path (2*i) (2*i+1) (by omega)).1) ?_
  intro i j ij
  change M.L (s j) (x (g (2*i))) = 1
  rw [M.L_conv sound.lawful (x (g (2*i))) (s j),other i j _ ij (.inl rfl)]; rfl

/-- In the absence of a half-graph the three possibilities occur locally
on a subsequence of any given infinite blue chain. -/
theorem BlueChain.localPattern (bx : BlueChain M x) (none : ∀ x y a b, ¬ HalfGraph M x y a b) :
    LocalPattern M x := by
  obtain ⟨g,ig,t,a,b,c,r,out⟩ := bx.pairSplitters
  have left (diff : a ≠ c) (red : Red a ∨ Red c) : LocalPattern M x := by
    have up : StrictMono (fun i : ℕ ↦ 3*i) := by intro i j lt; dsimp; omega
    apply differentTable none bx (ig.comp up) (y := fun j ↦ t (3*j+1) (3*j+2))
      (fun j ↦ out _ _ (by omega)) diff red
    · intro i j ij
      exact (r.labels (3*i) (3*j+1) (3*j+2) (by omega) (by omega)).1
    intro i j ij
    exact (r.labels (3*j+1) (3*j+2) (3*i) (by omega) (by omega)).2.2
  have mid (diff : b ≠ c) (red : Red b ∨ Red c) : LocalPattern M x := by
    have up : StrictMono (fun i : ℕ ↦ 2*i+1) := by intro i j lt; dsimp; omega
    apply differentTable none bx (ig.comp up) (y := fun j ↦ t 0 (2*j+2))
      (fun j ↦ out _ _ (by omega)) diff red
    · intro i j ij
      exact (r.labels 0 (2*i+1) (2*j+2) (by omega) (by omega)).2.1
    intro i j ij
    exact (r.labels 0 (2*j+2) (2*i+1) (by omega) (by omega)).2.2
  by_cases rc : Red c
  · by_cases ac : a = c
    · by_cases bc : b = c
      · subst a b
        exact equalTable bx ig r rc out
      exact mid bc (.inr rc)
    exact left ac (.inr rc)
  by_cases ra : Red a
  · exact left (fun e ↦ rc (e ▸ ra)) (.inl ra)
  by_cases rb : Red b
  · exact mid (fun e ↦ rc (e ▸ rb)) (.inl rb)
  refine ⟨g,ig,.inl ⟨t,⟨r.chain,r.path,r.independent,?_⟩,out⟩⟩
  intro i j k ij ki kj
  rcases lt_or_gt_of_ne ki with lt|gt
  · rw [(r.labels k i j lt ij).1]; exact ra
  rcases lt_or_gt_of_ne kj with lt|gt'
  · rw [(r.labels i k j gt lt).2.1]; exact rb
  rw [(r.labels i j k ij gt').2.2]; exact rc

namespace Subdivision

variable {t : ℕ → ℕ → X} (s : Subdivision M x t)

include s in
theorem separate {i j k l} (ij : i < j) (kl : k < l) (eq : t i j = t k l) :
    i = k ∧ j = l := by
  have a : i = k := by
    by_contra ik
    by_cases il : i = l
    · subst l
      have h := (s.path i j ij).1
      rw [eq,M.L_conv sound.lawful (t k i) (x i),(s.path k i kl).2] at h
      contradiction
    exact s.fresh _ _ _ kl ik il (.inl (eq ▸ (s.path i j ij).1))
  subst k
  refine ⟨rfl,?_⟩
  by_contra jl
  apply s.fresh _ _ _ kl (ne_of_gt ij) jl
  rw [← eq]
  exact reverseRed M (.inl (s.path i j ij).2)

include s in
theorem outside (i j k : ℕ) (ij : i < j) : t i j ≠ x k := by
  intro eq
  obtain ⟨d,bd,e⟩ := s.chain
  have h := (s.path i j ij).1
  rw [eq] at h
  rcases lt_trichotomy i k with lt|rfl|gt
  · rw [e _ _ lt] at h
    omega
  · rw [M.L_self] at h
    omega
  rw [flip M bd (e _ _ gt)] at h
  omega

end Subdivision

/-- Local structure on both of the infinite parts. Every splitter
provided by the local pattern is blue to both roots and to the entire
opposite infinite part. -/
def LocalPair (M : code.Rep X) :=
  ∃ (p q : X) (x y : ℕ → X), M.L p q = 3 ∧ BlueChain M x ∧ BlueChain M y ∧
    (∀ i j, M.L p (x i) = 1 ∧ M.L q (x i) = 1 ∧ M.L (x i) (y j) = 1 ∧
      M.L (y j) p = 1 ∧ M.L (y j) q = 1) ∧ LocalPattern M x ∧ LocalPattern M y

theorem PairChains.localPair (h : PairChains M) (none : ∀ x y a b, ¬ HalfGraph M x y a b) :
    LocalPair M := by
  obtain ⟨p,q,x,y,pq,bx,by',e⟩ := h
  exact ⟨p,q,x,y,pq,bx,by',e,bx.localPattern none,by'.localPattern none⟩

theorem catalogLocalPair {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    LocalPair R ∨ ∃ x y a b, HalfGraph R x y a b := by
  rcases catalogPairChains sat root with pair|half
  · apply or_iff_not_imp_right.mpr
    push Not
    exact pair.localPair
  exact .inr half


/-- Three infinite parts with all red arrows cycling between them.
Each part carries its own local pattern. The splitter vertices supplied
by that pattern see both opposite parts entirely in blue. -/
def LocalTriangles (M : code.Rep X) :=
  ∃ (x y z : ℕ → X) (a : ℕ), BlueChain M x ∧ BlueChain M y ∧ BlueChain M z ∧ Red a ∧
    (∀ i j, M.L (x i) (y j) = a ∧ M.L (y i) (z j) = a ∧ M.L (z i) (x j) = a) ∧
    LocalPattern M x ∧ LocalPattern M y ∧ LocalPattern M z

theorem InfiniteTriangles.localTriangles (h : InfiniteTriangles M)
    (none : ∀ x y a b, ¬ HalfGraph M x y a b) : LocalTriangles M := by
  obtain ⟨x,y,z,a,bx,by',bz,ra,e⟩ := h
  exact ⟨x,y,z,a,bx,by',bz,ra,e,bx.localPattern none,by'.localPattern none,bz.localPattern none⟩

theorem catalogLocalTriangles {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    LocalTriangles R ∨ ∃ x y a b, HalfGraph R x y a b := by
  have : Nonempty X := ⟨root⟩
  apply or_iff_not_imp_right.mpr
  push Not
  exact fun none ↦ (trianglesOfNoHalf none).localTriangles none


/-- Every infinite blue chain has an infinite subsequence with individual
red contacts on a second blue chain. There are no other red edges among
the two chains. -/
theorem BlueChain.individualContacts (bx : BlueChain M x)
    (none : ∀ x y a b, ¬ HalfGraph M x y a b) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ y a, BlueChain M y ∧ Red a ∧
      (∀ i, M.L (y i) (x (g i)) = a) ∧
      ∀ i j, i ≠ j → ¬ Red (M.L (y i) (x (g j))) := by
  obtain ⟨g,ig,pat⟩ := bx.localPattern none
  rcases pat with ⟨t,s,_⟩ | ⟨_,v,a,s,_⟩ | ⟨_,v,a,s,_⟩
  · let u (i : ℕ) := t (2*i) (2*i+1)
    have inj : Function.Injective u := by
      intro i j e
      have h := (s.separate (i := 2*i) (j := 2*i+1) (k := 2*j) (l := 2*j+1)
        (by omega) (by omega) e).1
      omega
    obtain ⟨f,d,up,r⟩ := thin fun i j ↦ (⟨M.L (u i) (u j),M.lt _ _⟩ : Fin 5)
    have chain := constChain (inj.comp up.injective) d
      (fun _ _ lt ↦ congrArg Fin.val (r _ _ lt))
    have inc : StrictMono (fun i ↦ 2 * f i) := by
      intro i j ij
      have := up ij
      dsimp
      omega
    refine ⟨_,ig.comp inc,u ∘ f,2,chain,.inr rfl,?_,?_⟩
    · intro i
      have e : M.L (x (g (2*f i))) (u (f i)) = 1 :=
        (s.path (2*f i) (2*f i+1) (by omega)).1
      change M.L (u (f i)) (x (g (2*f i))) = 2
      rw [M.L_conv sound.lawful (x (g (2*f i))) (u (f i)),e]
      rfl
    intro i j ij hit
    have := up.injective.ne ij
    exact s.fresh (2*f i) (2*f i+1) (2*f j) (by omega) (by omega) (by omega) (reverseRed M hit)
  · exact ⟨g,ig,v,a,s.third,s.base.red,fun i ↦ (s.diagonal i).2,fun _ _ e ↦ (s.other _ _ e).1⟩
  exact ⟨g,ig,v,a,s.third,s.red,fun i ↦ (s.diagonal i).2.2,fun _ _ e ↦ (s.other _ _ e).2.1⟩

/-- One side of the induced matching may be required to lie in any
prescribed infinite set, and both sides can avoid a finite set. -/
theorem matchingInEveryInfiniteSet (none : ∀ x y a b, ¬ HalfGraph M x y a b)
    {S : Set X} (inf : S.Infinite) (E : Finset X) :
    ∃ x y a, BlueChain M x ∧ BlueChain M y ∧ Red a ∧
      (∀ i, x i ∈ S ∧ x i ∉ E ∧ y i ∉ E ∧ M.L (y i) (x i) = a) ∧
      ∀ i j, i ≠ j → ¬ Red (M.L (y i) (x j)) := by
  obtain ⟨x,bx,mem⟩ := chainIn M (inf.sdiff E.finite_toSet)
  obtain ⟨g,ig,y,a,by',ra,diag,off⟩ := bx.individualContacts none
  have fin : (y ⁻¹' (↑E : Set X)).Finite :=
    E.finite_toSet.preimage (chainInjective M by').injOn
  obtain ⟨n,bound⟩ := fin.bddAbove
  let f (i : ℕ) := n+1+i
  have up : StrictMono f := fun i j e ↦ Nat.add_lt_add_left e _
  refine ⟨x ∘ (g ∘ f),y ∘ f,a,chainSub bx (ig.comp up),chainSub by' up,ra,
    fun i ↦ ⟨(mem _).1,(mem _).2,?_,diag _⟩,fun _ _ ij ↦ off _ _ (up.injective.ne ij)⟩
  intro hit
  have le : f i ≤ n := bound (show f i ∈ y ⁻¹' (↑E : Set X) from hit)
  unfold f at le
  omega

end RACatalog.S0N2.RA79
