/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Private
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Two levels of common red neighbours in 79₈₃

In the presence of two levels, one infinite set supplies arbitrarily
large finite selections with infinitely many neighbours in a second set.
Any finite selection on both sides then has infinitely many common pages.
Otherwise the rich covers and matchings satisfy sparsity constraints.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra Filter

variable {X : Type*} (M : code.Rep X)

/-- Two nested instances of the common neighbour property. -/
def Nested :=
  ∃ A T : X → Prop, Rich M A ∧ (∀ x, T x → A x) ∧
    Set.Infinite {x | T x} ∧ RichIn M T A

theorem nestedRectangles (nest : Nested M) :
    ∃ T : Set X, T.Infinite ∧ ∀ F : Finset X, ↑F ⊆ T →
      ∃ B : Set X, B.Infinite ∧ (∀ x ∈ F, ∀ y ∈ B, Red (M.L x y)) ∧
        ∀ G : Finset X, ↑G ⊆ B →
          Set.Infinite {z | (∀ x ∈ F, Red (M.L x z)) ∧ ∀ y ∈ G, Red (M.L y z)} := by
  classical
  obtain ⟨A,T,r,sub,inf,s⟩ := nest
  refine ⟨{x | T x},inf,fun F ft ↦ ?_⟩
  let B := {y | A y ∧ ∀ x ∈ F, Red (M.L x y)}
  refine ⟨B,?_,fun x hx _ h ↦ h.2 x hx,fun G gb fin ↦ ?_⟩
  · intro fin
    obtain ⟨y,out,ay,red⟩ := s (F ∪ fin.toFinset)
    exact out (Finset.mem_union_right _ (fin.mem_toFinset.mpr
      ⟨ay,fun x hx ↦ red x (Finset.mem_union_left _ hx) (ft hx)⟩))
  · obtain ⟨z,out,red⟩ := r (F ∪ G ∪ fin.toFinset)
    exact out (Finset.mem_union_right _ (fin.mem_toFinset.mpr
      ⟨fun x hx ↦ red x (by simp [hx]) (sub x (ft hx)),
       fun y hy ↦ red y (by simp [hy]) (gb hy).1⟩))

/-- The vertices of T cannot be red to one another. A neighbour of
both inside A would give a red triangle inside a rich set. -/
theorem nestedIndependent {A T : X → Prop} (r : Rich M A)
    (sub : ∀ x, T x → A x) (s : RichIn M T A) : Independent M T := by
  classical
  intro x y tx ty xy
  obtain ⟨z,_,az,t⟩ := s {x,y}
  have xz := t x (by simp) tx
  have yz := t y (by simp) ty
  obtain ⟨w,_,u⟩ := r {x,y,z}
  have rx := u x (by simp) (sub x tx)
  have ry := u y (by simp) (sub y ty)
  have rz := u z (by simp) az
  have a : M.L x w ≠ M.L y w := fun e ↦ sameRed M rx e xy
  have b : M.L x w ≠ M.L z w := fun e ↦ sameRed M rx e xz
  have c : M.L y w ≠ M.L z w := fun e ↦ sameRed M ry e yz
  unfold Red at rx ry rz
  omega

theorem locate {A B C D : X → Prop} (cover : ∀ x, A x ∨ B x ∨ C x)
    (d : Rich M D) : RichIn M D A ∨ RichIn M D B ∨ RichIn M D C := by
  classical
  by_contra! n
  unfold RichIn at n
  push Not at n
  obtain ⟨⟨F,a⟩,⟨G,b⟩,H,c⟩ := n
  obtain ⟨y,out,all⟩ := d (F ∪ G ∪ H)
  rcases cover y with ay | by' | cy
  · obtain ⟨x,e,dx,nr⟩ := a y (fun e ↦ out (by simp [e])) ay
    exact nr (all x (by simp [e]) dx)
  · obtain ⟨x,e,dx,nr⟩ := b y (fun e ↦ out (by simp [e])) by'
    exact nr (all x (by simp [e]) dx)
  · obtain ⟨x,e,dx,nr⟩ := c y (fun e ↦ out (by simp [e])) cy
    exact nr (all x (by simp [e]) dx)

/-- In the absence of nested common neighbourhoods, any rich set meets
at least one class of every rich three-set cover in just finitely many points. -/
theorem finiteIntersection {A B C D : X → Prop} (none : ¬ Nested M)
    (a : Rich M A) (b : Rich M B) (c : Rich M C) (cover : ∀ x, A x ∨ B x ∨ C x)
    (d : Rich M D) :
    Set.Finite {x | D x ∧ A x} ∨ Set.Finite {x | D x ∧ B x} ∨ Set.Finite {x | D x ∧ C x} := by
  have bound {P} (r : Rich M P) (t : RichIn M D P) : Set.Finite {x | D x ∧ P x} := by
    by_contra inf
    apply none
    refine ⟨P,fun x ↦ D x ∧ P x,r,fun _ h ↦ h.2,inf,fun F ↦ ?_⟩
    obtain ⟨y,out,py,all⟩ := t F
    exact ⟨y,out,py,fun x hx h ↦ all x hx h.1⟩
  rcases locate M cover d with p | p | p
  · exact .inl (bound a p)
  · exact .inr (.inl (bound b p))
  · exact .inr (.inr (bound c p))

/-- Thin a sequence so that all strictly increasing pairs have the same
finite label. -/
theorem thin {Y : Type*} [Finite Y] (c : ℕ → ℕ → Y) :
    ∃ (g : ℕ → ℕ) (d : Y), StrictMono g ∧ ∀ i j, i < j → c (g i) (g j) = d := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let u : Filter ℕ := U
  have : u.NeBot := inferInstanceAs (U : Filter ℕ).NeBot
  have stab (f : ℕ → Y) : ∃ y, ∀ᶠ n in u, f n = y :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun n ↦ ⟨f n,rfl⟩)
  choose val ev using fun i ↦ stab (c i)
  obtain ⟨d,freq⟩ := stab val
  have next (s : Finset ℕ) (h : ∀ i ∈ s, val i = d) :
      ∃ j, val j = d ∧ ∀ i ∈ s, i < j ∧ c i j = d := by
    have e : ∀ᶠ j in u, ∀ i ∈ s, i < j ∧ c i j = d := by
      apply (eventually_all_finset s).mpr
      intro i hi
      exact ((eventually_gt_atTop i).filter_mono (Ultrafilter.of_le _)).and
        ((ev i).mono fun _ eq ↦ eq.trans (h i hi))
    exact (freq.and e).exists
  obtain ⟨g,_,p⟩ := exists_seq_of_forall_finset_exists (fun i ↦ val i = d)
    (fun i j ↦ i < j ∧ c i j = d) next
  exact ⟨g,d,fun i j ij ↦ (p i j ij).1,fun i j ij ↦ (p i j ij).2⟩

private theorem nesting {A : X → Prop} (r : Rich M A) (x y : ℕ → X)
    (ax : ∀ i, A (x i)) (ay : ∀ i, A (y i))
    (ex : Function.Injective x) (ey : Function.Injective y)
    (cross : ∀ i j, i < j → Red (M.L (x i) (y j))) : Nested M := by
  classical
  refine ⟨A,(· ∈ Set.range x),r,?_,Set.infinite_range_of_injective ex,fun F ↦ ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ax i
  have one (a : X) : ∀ᶠ j in atTop, y j ≠ a ∧ (a ∈ Set.range x → Red (M.L a (y j))) := by
    apply Eventually.and
    · by_cases h : a ∈ Set.range y
      · obtain ⟨i,rfl⟩ := h
        exact (eventually_gt_atTop i).mono fun _ e ↦ ey.ne (Ne.symm e.ne)
      · exact Eventually.of_forall fun j e ↦ h ⟨j,e⟩
    · by_cases h : a ∈ Set.range x
      · obtain ⟨i,rfl⟩ := h
        exact (eventually_gt_atTop i).mono fun j e _ ↦ cross i j e
      · exact Eventually.of_forall fun _ e ↦ (h e).elim
  obtain ⟨j,good⟩ := ((eventually_all_finset F).mpr (fun a _ ↦ one a)).exists
  exact ⟨y j,fun e ↦ (good _ e).1 rfl,ay j,fun a ha ↦ (good a ha).2⟩

/-- If the two-level configuration is absent, an infinite matching in a rich
set thins to one with an identical all-blue matrix on every increasing pair. -/
theorem orderedMatching (none : ¬ Nested M) {A : X → Prop} (r : Rich M A)
    (edges : ∀ F : Finset X, ¬ IndependentOff M F A) (E : Finset X) :
    ∃ (p : ℕ → Bool → X) (b : Bool → Bool → ℕ),
      (∀ i u, p i u ∉ E ∧ A (p i u)) ∧ (∀ i, M.L (p i false) (p i true) = 1) ∧
      (∀ u v, b u v = 3 ∨ b u v = 4) ∧
      ∀ i j, i < j → ∀ u v, M.L (p i u) (p j v) = b u v := by
  classical
  obtain ⟨f,hf,sep⟩ := matching M E edges
  let q (i : ℕ) (u : Bool) := if u then (f i).2 else (f i).1
  have mem (i u) : q i u ∈ ({(f i).1,(f i).2} : Set X) := by cases u <;> simp [q]
  have diff {i j : ℕ} (ij : i ≠ j) (u v) : q i u ≠ q j v :=
    fun e ↦ Set.disjoint_left.mp (sep ij) (mem i u) (e.symm ▸ mem j v)
  let c (i j : ℕ) (u v : Bool) : Fin 5 := ⟨M.L (q i u) (q j v),M.lt _ _⟩
  obtain ⟨g,d,inc,same⟩ := thin c
  let p := fun i ↦ q (g i)
  have a (i u) : p i u ∉ E ∧ A (p i u) := by
    obtain ⟨l,h,_,x,y⟩ := hf (g i)
    cases u
    · exact ⟨l,x⟩
    · exact ⟨h,y⟩
  have inj (u) : Function.Injective (fun i ↦ p i u) := by
    intro i j e
    by_contra n
    exact diff (inc.injective.ne n) u u e
  have eq (i j) (ij : i < j) (u v) : M.L (p i u) (p j v) = (d u v).val :=
    congrArg (fun t ↦ (t u v).val) (same i j ij)
  refine ⟨p,fun u v ↦ (d u v).val,a,fun i ↦ (hf (g i)).2.2.1,fun u v ↦ ?_,eq⟩
  have nz : (d u v).val ≠ 0 := fun e ↦ diff (inc (show 0 < 1 by decide)).ne u v
    ((M.eq_zero_iff _ _).mp ((eq 0 1 (by decide) u v).trans e))
  have nr : ¬ Red (d u v).val := fun red ↦ none (nesting M r
    (fun i ↦ p i u) (fun j ↦ p j v) (fun i ↦ (a i u).2) (fun j ↦ (a j v).2)
    (inj u) (inj v) (fun i j ij ↦ by rw [eq i j ij]; exact red))
  unfold Red at nr
  change (d u v).val = 3 ∨ (d u v).val = 4
  omega

/-- Either the matched pairs occur one after another, or the two shores
are completely ordered across different indices. -/
theorem orderShapes (p : ℕ → Bool → X) (b : Bool → Bool → ℕ)
    (blue : ∀ u v, b u v = 3 ∨ b u v = 4)
    (eq : ∀ i j, i < j → ∀ u v, M.L (p i u) (p j v) = b u v) :
    (∀ u v, b u v = 3) ∨ (∀ u v, b u v = 4) ∨
      (b false true = 3 ∧ b true false = 4) ∨
      (b false true = 4 ∧ b true false = 3) := by
  have cross (u v : Bool) (a : ℕ) (ha : a = 3 ∨ a = 4)
      (uv : b u v = a) (vu : b v u = a) : b u u = a := by
    have nr : ¬ Red (M.L (p 0 u) (p 2 u)) := by
      rw [eq 0 2 (by decide)]
      have := blue u u
      unfold Red
      omega
    exact (eq 0 2 (by decide) u u).symm.trans (step M ha
      ((eq 0 1 (by decide) u v).trans uv) ((eq 1 2 (by decide) v u).trans vu) nr)
  rcases blue false true with f | f <;> rcases blue true false with t | t
  · left
    intro u v
    cases u <;> cases v
    · exact cross _ _ _ (.inl rfl) f t
    · exact f
    · exact t
    · exact cross _ _ _ (.inl rfl) t f
  · exact .inr (.inr (.inl ⟨f,t⟩))
  · exact .inr (.inr (.inr ⟨f,t⟩))
  · right; left
    intro u v
    cases u <;> cases v
    · exact cross _ _ _ (.inr rfl) f t
    · exact f
    · exact t
    · exact cross _ _ _ (.inr rfl) t f

/-- A homogeneous induced matching whose finite selections have arbitrarily
many common cyclic completions. -/
def OrderedBooks (E : Finset X) :=
  ∃ (p : ℕ → Bool → X) (b : Bool → Bool → ℕ),
    (∀ i u, p i u ∉ E) ∧ (∀ i, M.L (p i false) (p i true) = 1) ∧
    (∀ u v, b u v = 3 ∨ b u v = 4) ∧
    (∀ i j, i < j → ∀ u v, M.L (p i u) (p j v) = b u v) ∧
    ∀ J : Finset ℕ, Set.Infinite {z | ∀ i ∈ J,
      M.L (p i true) z = 1 ∧ M.L z (p i false) = 1}

/-- An unconditional split in the original base. In the second case, the
matching can avoid any finite set. The first case gives `nestedRectangles`. -/
theorem rectangleOrMatching [Nonempty X] :
    Nested M ∨ ∀ E : Finset X, OrderedBooks M E := by
  classical
  by_cases n : Nested M
  · exact .inl n
  right
  intro E
  obtain ⟨root⟩ := ‹Nonempty X›
  choose l h w spec pins using returns M root (.inl rfl) (.inl rfl)
  obtain ⟨P,_⟩ := frameOfReturns M l h w spec
  obtain ⟨A,_,rich,edges⟩ := matchingClass M P
  obtain ⟨p,b,all,red,blue,eq⟩ := orderedMatching M n rich edges E
  refine ⟨p,b,fun i u ↦ (all i u).1,red,blue,eq,fun J fin ↦ ?_⟩
  let S := J.image (fun i ↦ p i false) ∪ J.image (fun i ↦ p i true)
  obtain ⟨z,out,hit⟩ := rich (S ∪ fin.toFinset)
  apply out
  apply Finset.mem_union_right
  apply fin.mem_toFinset.mpr
  intro i hi
  have l : p i false ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
  have h : p i true ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  exact redTriangle M (red i) (hit _ (Finset.mem_union_left _ l) (all i false).2)
    (hit _ (Finset.mem_union_left _ h) (all i true).2)

/-- The split, stated for the actual catalog network. -/
theorem catalogRectangleOrMatching {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    Nested R ∨ ∀ E : Finset X, OrderedBooks R E := by
  have : Nonempty X := ⟨root⟩
  exact rectangleOrMatching (sound.repOfNetwork sat)

/-- The nested case already gives a red triangle with alternative
completions on all three edges. -/
theorem notNestedOfPrivate (h : PrivateTriangles M) : ¬ Nested M := by
  classical
  rintro ⟨A,T,r,sub,inf,s⟩
  obtain ⟨x,tx⟩ := inf.nonempty
  obtain ⟨y,ty,ne⟩ := inf.exists_notMem_finset {x}
  obtain ⟨u,_,au,p⟩ := s {x,y}
  obtain ⟨v,out,av,q⟩ := s {x,y,u}
  have xu := p x (by simp) tx
  rcases starOfRich M h r x u (sub x tx) au xu with l | l
  · exact out (by simp [l v av (q x (by simp) tx)])
  · exact ne (Finset.mem_singleton.mpr
      (l y (sub y ty) (reverseRed M (p y (by simp) ty))))

/-- Both classes can be fixed in advance for the induced matching
and its common pages. The class of the matching is W or L. -/
theorem privateFrameGrid (priv : PrivateTriangles M) (P : Frame M) :
    (∀ E, PrivateGridIn M E P.W P.L) ∨ (∀ E, PrivateGridIn M E P.L P.H) ∨
      (∀ E, PrivateGridIn M E P.L P.W) := by
  classical
  rcases privateMatchingSide M priv P with w | l
  · left
    refine fun E ↦ privateGridIn M priv E w ?_
    intro F
    obtain ⟨t,lt,e⟩ := P.frequent F
    refine ⟨t,fun ft ↦ ?_,lt,fun x fx wx ↦ by rw [e x fx]; exact P.fw x wx⟩
    have eq := (e t ft).trans (P.fl t lt)
    rw [M.L_self] at eq
    have := P.blue
    omega
  right
  rcases locate M P.cover P.richL with a | a | a
  · have inf : Set.Infinite {x | P.L x} := by
      intro fin
      apply l fin.toFinset
      exact fun _ _ hx _ out _ ↦ (out (fin.mem_toFinset.mpr hx)).elim
    exact (notNestedOfPrivate M priv ⟨P.L,P.L,P.richL,fun _ h ↦ h,inf,a⟩).elim
  · exact .inl fun E ↦ privateGridIn M priv E l a
  · exact .inr fun E ↦ privateGridIn M priv E l a

end RACatalog.S0N2.RA79
