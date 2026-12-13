/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Disjoint
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Unique triangle completions for 79₈₃

If every red triangle has an edge with a unique completion, every rich set
induces a star forest. This controls intersections of rich sets and forces
an induced matching with private edges to arbitrarily many common pages.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra Filter

variable {X : Type*} (M : code.Rep X)

/-- On a red edge, any common red neighbour completes a directed cycle. -/
def Page (x y z : X) := Red (M.L x z) ∧ Red (M.L y z)

/-- The edge has no completion other than the indicated point. -/
def Private (x y z : X) := ∀ u, Page M x y u → u = z

/-- In this branch every red triangle has a private edge. -/
def PrivateTriangles :=
  ∀ x y z, Red (M.L x y) → Page M x y z →
    Private M x y z ∨ Private M x z y ∨ Private M y z x

/-- Every edge has a leaf as one of its endpoints. -/
def StarForest (A : X → Prop) :=
  ∀ x y, A x → A y → Red (M.L x y) →
    (∀ t, A t → Red (M.L x t) → t = y) ∨
    (∀ t, A t → Red (M.L y t) → t = x)

variable (priv : PrivateTriangles M)

include priv in
/-- A path on four vertices in a rich set would give a red triangle with
alternative completions on all three edges. -/
theorem starOfRich {A : X → Prop} (rich : Rich M A) : StarForest M A := by
  classical
  intro x y ax ay xy
  by_contra! n
  obtain ⟨⟨u,au,xu,uy⟩,v,av,yv,vx⟩ := n
  obtain ⟨z,_,red⟩ := rich {x,y,u,v}
  obtain ⟨w,fresh,red'⟩ := rich {x,y,z}
  rcases priv x y z xy ⟨red x (by simp) ax,red y (by simp) ay⟩ with p | p | p
  · have e := p w ⟨red' x (by simp) ax,red' y (by simp) ay⟩
    exact fresh (by simp [e])
  · exact uy (p u ⟨xu,reverseRed M (red u (by simp) au)⟩)
  · exact vx (p v ⟨yv,reverseRed M (red v (by simp) av)⟩)

private theorem commonUnique {A : X → Prop} (star : StarForest M A)
    {x y u v : X} (ax : A x) (ay : A y) (ne : x ≠ y) (au : A u) (av : A v)
    (pu : Page M x y u) (pv : Page M x y v) : u = v := by
  rcases star x u ax au pu.1 with hx | hu
  · exact (hx v av pv.1).symm
  · exact (ne (hu y ay (reverseRed M pu.2)).symm).elim

/-- Two sets meet in at most one point. -/
def SmallMeet (A B : X → Prop) :=
  ∀ x y, A x → B x → A y → B y → x = y

include priv in
/-- Any rich set has at most one point of at least one class in *any*
cover by three rich sets. Otherwise a common red neighbour of six
points has only three possible locations. -/
theorem smallIntersection {A B C D : X → Prop} (a : Rich M A) (b : Rich M B)
    (c : Rich M C) (cover : ∀ x, A x ∨ B x ∨ C x) (d : Rich M D) :
    SmallMeet D A ∨ SmallMeet D B ∨ SmallMeet D C := by
  classical
  have bound {P : X → Prop} (r : Rich M P) (n : ¬ SmallMeet D P) :
      ∃ F : Finset X, ∀ z ∉ F, (∀ x ∈ F, D x → Red (M.L x z)) → ¬ P z := by
    unfold SmallMeet at n
    push Not at n
    obtain ⟨x,y,dx,px,dy,py,ne⟩ := n
    by_cases e : ∃ u, P u ∧ Page M x y u
    · obtain ⟨u,pu,h⟩ := e
      refine ⟨{x,y,u},fun z out red pz ↦ ?_⟩
      have eq := commonUnique M (starOfRich M priv r) px py ne pz pu
        ⟨red x (by simp) dx,red y (by simp) dy⟩ h
      exact out (by simp [eq])
    · exact ⟨{x,y},fun z _ red pz ↦ e ⟨z,pz,red x (by simp) dx,red y (by simp) dy⟩⟩
  by_contra! n
  obtain ⟨F,f⟩ := bound a n.1
  obtain ⟨G,g⟩ := bound b n.2.1
  obtain ⟨H,h⟩ := bound c n.2.2
  obtain ⟨z,out,red⟩ := d (F ∪ G ∪ H)
  rcases cover z with p | p | p
  · exact f z (fun e ↦ out (by simp [e])) (fun x e ↦ red x (by simp [e])) p
  · exact g z (fun e ↦ out (by simp [e])) (fun x e ↦ red x (by simp [e])) p
  · exact h z (fun e ↦ out (by simp [e])) (fun x e ↦ red x (by simp [e])) p


include priv in
/-- At least one of the three covering sets meets each of the others
in at most one point. -/
theorem sparseCover {A B C : X → Prop} (a : Rich M A) (b : Rich M B)
    (c : Rich M C) (cover : ∀ x, A x ∨ B x ∨ C x) :
    (SmallMeet A B ∧ SmallMeet A C) ∨ (SmallMeet B A ∧ SmallMeet B C) ∨
      (SmallMeet C A ∧ SmallMeet C B) := by
  have rev {P Q : X → Prop} (s : SmallMeet P Q) : SmallMeet Q P :=
    fun x y q p q' p' ↦ s x y p q p' q'
  have ha : SmallMeet A B ∨ SmallMeet A C := by
    rcases smallIntersection M priv a b c cover a with e | e
    · exact .inl (fun x y p _ q _ ↦ e x y p p q q)
    · exact e
  have hb : SmallMeet B A ∨ SmallMeet B C := by
    rcases smallIntersection M priv a b c cover b with e | e | e
    · exact .inl e
    · exact .inl (fun x y p _ q _ ↦ e x y p p q q)
    · exact .inr e
  have hc : SmallMeet C A ∨ SmallMeet C B := by
    rcases smallIntersection M priv a b c cover c with e | e | e
    · exact .inl e
    · exact .inr e
    · exact .inr (fun x y p _ q _ ↦ e x y p p q q)
  rcases ha with ab | ac
  · rcases hc with ca | cb
    · exact .inl ⟨ab,rev ca⟩
    · exact .inr (.inl ⟨rev ab,rev cb⟩)
  · rcases hb with ba | bc
    · exact .inl ⟨rev ba,ac⟩
    · exact .inr (.inr ⟨rev ac,rev bc⟩)

/-- A page with the designated spoke private. -/
def PrivatePage (d : Bool) (p : X × X) (z : X) :=
  M.L p.2 z = 1 ∧ M.L z p.1 = 1 ∧
    if d then Private M p.1 z p.2 else Private M p.2 z p.1

private theorem uniformPages {Z : X → Prop} (f : ℕ → X × X)
    (common : ∀ J : Finset ℕ, Set.Infinite {z | Z z ∧ ∀ i ∈ J,
      M.L (f i).2 z = 1 ∧ M.L z (f i).1 = 1})
    (pick : ∀ i z, M.L (f i).2 z = 1 → M.L z (f i).1 = 1 →
      ∃ d, PrivatePage M d (f i) z) :
    ∃ (d : Bool) (g : ℕ → ℕ), Function.Injective g ∧
      ∀ J : Finset ℕ, Set.Infinite {z | Z z ∧ ∀ i ∈ J, PrivatePage M d (f (g i)) z} := by
  classical
  let I := Finset ℕ × Finset X
  have get (D : I) : ∃ z ∉ D.2, Z z ∧ ∀ i ∈ D.1, ∃ d, PrivatePage M d (f i) z := by
    obtain ⟨z,⟨cz,hz⟩,out⟩ := (common D.1).exists_notMem_finset D.2
    exact ⟨z,out,cz,fun i hi ↦ pick i z (hz i hi).1 (hz i hi).2⟩
  choose z out loc all using get
  let U := Ultrafilter.of (atTop : Filter I)
  let u : Filter I := U
  have : u.NeBot := inferInstanceAs (U : Filter I).NeBot
  have above (D : I) : ∀ᶠ T in u, D ≤ T :=
    (eventually_ge_atTop D).filter_mono (Ultrafilter.of_le _)
  have one (i : ℕ) : ∃ d, ∀ᶠ T in u, PrivatePage M d (f i) (z T) := by
    apply Ultrafilter.eventually_exists_iff.mp
    exact (above ({i},∅)).mono fun T sub ↦ all T i (sub.1 (Finset.mem_singleton_self i))
  choose side ev using one
  obtain ⟨d,inf⟩ := Finite.exists_infinite_fiber side
  let e := Infinite.natEmbedding (side ⁻¹' {d})
  let g (i) := (e i).val
  refine ⟨d,g,fun _ _ ne ↦ e.injective (Subtype.ext ne),fun J fin ↦ ?_⟩
  have together : ∀ᶠ T in u, ∀ i ∈ J, PrivatePage M d (f (g i)) (z T) := by
    apply (eventually_all_finset J).mpr
    intro i _
    have eq : side (g i) = d := (e i).property
    exact eq ▸ ev (g i)
  obtain ⟨T,sub,p⟩ := ((above (∅,fin.toFinset)).and together).exists
  exact out T (sub.2 (fin.mem_toFinset.mpr ⟨loc T,p⟩))


/-- A matching with no other red edges among its endpoints. The side d
is fixed for the whole sequence, before any common page is chosen. -/
def PrivateGridIn (E : Finset X) (A Z : X → Prop) :=
  ∃ (d : Bool) (f : ℕ → X × X),
    (∀ i, (f i).1 ∉ E ∧ (f i).2 ∉ E ∧ M.L (f i).1 (f i).2 = 1 ∧ A (f i).1 ∧ A (f i).2) ∧
    (∀ i j, i ≠ j → ∀ x ∈ ({(f i).1,(f i).2} : Set X),
      ∀ y ∈ ({(f j).1,(f j).2} : Set X), M.L x y = 3 ∨ M.L x y = 4) ∧
    ∀ J : Finset ℕ, Set.Infinite {z | Z z ∧ ∀ i ∈ J, PrivatePage M d (f i) z}

include priv in
theorem privateGridIn (E : Finset X) {A Z : X → Prop}
    (edges : ∀ F : Finset X, ¬ IndependentOff M F A) (rich : RichIn M A Z) :
    PrivateGridIn M E A Z := by
  classical
  obtain ⟨f,hf,sep,common⟩ := matchingIn M E edges rich
  have pick (i z) (yz : M.L (f i).2 z = 1) (zx : M.L z (f i).1 = 1) :
      ∃ d, PrivatePage M d (f i) z := by
    rcases priv _ _ z (.inl (hf i).2.2.1) ⟨reverseRed M (.inl zx),.inl yz⟩ with h | h | h
    · obtain ⟨w,⟨_,all⟩,ne⟩ := (common {i}).exists_notMem_finset {z}
      obtain ⟨a,b⟩ := all i (by simp)
      exact (ne (Finset.mem_singleton.mpr (h w ⟨reverseRed M (.inl b),.inl a⟩))).elim
    · exact ⟨true,yz,zx,h⟩
    · exact ⟨false,yz,zx,h⟩
  obtain ⟨d,g,inj,pages⟩ := uniformPages M f common pick
  let e := f ∘ g
  refine ⟨d,e,fun i ↦ hf (g i),?_,pages⟩
  intro i j ij x xi y yj
  have dis : Disjoint ({(e i).1,(e i).2} : Set X) {(e j).1,(e j).2} :=
    sep (inj.ne ij)
  have nz : M.L x y ≠ 0 := fun h ↦ Set.disjoint_left.mp dis xi
    (((M.eq_zero_iff _ _).mp h).symm ▸ yj)
  obtain ⟨z,_,all⟩ := (pages {i,j}).nonempty
  obtain ⟨iz,zi,pi⟩ := all i (by simp)
  obtain ⟨jz,zj,pj⟩ := all j (by simp)
  have right (s t : ℕ) (st : s ≠ t) (a : PrivatePage M d (e s) z)
      (b : PrivatePage M d (e t) z) : ¬ Red (M.L (e s).1 (e t).2) := by
    intro r
    have ds : Disjoint ({(e s).1,(e s).2} : Set X) {(e t).1,(e t).2} :=
      sep (inj.ne st)
    cases d
    · have eq := b.2.2 _ ⟨reverseRed M r,.inl a.2.1⟩
      exact Set.disjoint_left.mp ds (show (e s).1 ∈ _ by simp) (by simp [eq])
    · have eq := a.2.2 _ ⟨r,reverseRed M (.inl b.1)⟩
      exact Set.disjoint_left.mp ds (show (e s).2 ∈ _ by simp) (by simp [← eq])
  have a : PrivatePage M d (e i) z := ⟨iz,zi,pi⟩
  have b : PrivatePage M d (e j) z := ⟨jz,zj,pj⟩
  have nr : ¬ Red (M.L x y) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at xi yj
    rcases xi with rfl | rfl <;> rcases yj with rfl | rfl
    · exact comparable M (.inl rfl) zi zj
    · exact right i j ij a b
    · exact fun r ↦ right j i (Ne.symm ij) b a (reverseRed M r)
    · exact sameRed M (.inl iz) (iz.trans jz.symm)
  have lt : M.L x y < 5 := M.lt _ _
  unfold Red at nr
  omega


/-- The unrestricted grid. -/
def PrivateGrid (E : Finset X) :=
  ∃ (d : Bool) (f : ℕ → X × X),
    (∀ i, (f i).1 ∉ E ∧ (f i).2 ∉ E ∧ M.L (f i).1 (f i).2 = 1) ∧
    (∀ i j, i ≠ j → ∀ x ∈ ({(f i).1,(f i).2} : Set X),
      ∀ y ∈ ({(f j).1,(f j).2} : Set X), M.L x y = 3 ∨ M.L x y = 4) ∧
    ∀ J : Finset ℕ, Set.Infinite {z | ∀ i ∈ J, PrivatePage M d (f i) z}

include priv in
theorem privateGrid [Nonempty X] (E : Finset X) : PrivateGrid M E := by
  classical
  obtain ⟨root⟩ := ‹Nonempty X›
  choose l h w spec _ using returns M root (.inl rfl) (.inl rfl)
  obtain ⟨P,_⟩ := frameOfReturns M l h w spec
  obtain ⟨A,_,rich,edges⟩ := matchingClass M P
  suffices h : PrivateGridIn M E A (fun _ ↦ True) by
    obtain ⟨d,f,hf,sep,pages⟩ := h
    exact ⟨d,f,fun i ↦ ⟨(hf i).1,(hf i).2.1,(hf i).2.2.1⟩,sep,fun J ↦ by simpa using pages J⟩
  apply privateGridIn M priv E edges
  intro F
  obtain ⟨z,o,r⟩ := rich F
  exact ⟨z,o,trivial,r⟩

include priv in
theorem thinPairsOfRich {A : X → Prop} (a : Rich M A) : ThinPairs M A := by
  intro x y hx hy ne
  apply Set.Subsingleton.finite
  exact fun _ u _ v ↦ commonUnique M (starOfRich M priv a) hx hy ne u.1 v.1 u.2 v.2

include priv in
/-- A single one of the lower and separating classes works outside
every finite set. The upper class alone cannot supply all matchings. -/
theorem privateMatchingSide (P : Frame M) :
    (∀ F : Finset X, ¬ IndependentOff M F P.W) ∨
    (∀ F : Finset X, ¬ IndependentOff M F P.L) := by
  classical
  by_contra! no
  obtain ⟨⟨E,w⟩,F,l⟩ := no
  apply twoSideObstruction M P (E ∪ F)
    (fun _ _ a b s t ↦ l a b (mt (Finset.mem_union_right _) s) (mt (Finset.mem_union_right _) t))
    (fun _ _ a b s t ↦ w a b (mt (Finset.mem_union_left _) s) (mt (Finset.mem_union_left _) t))
  exact .inr (thinPairsOfRich M priv P.richH)

/-- Membership of old points in the three red neighbourhoods. -/
def Trace (F : Finset X) (z x : X) := x ∈ F ∧ Red (M.L x z)

/-- Extend a finite observation of three red neighbourhoods to a global
rich cover. This does not require the private triangle assumption. -/
theorem coverTest (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ a b c, a ∉ G → b ∉ G → c ∉ G →
      (∀ x ∈ G, Red (M.L x a) ∨ Red (M.L x b) ∨ Red (M.L x c)) →
      ∃ A B C : X → Prop, Rich M A ∧ Rich M B ∧ Rich M C ∧
        (∀ x, A x ∨ B x ∨ C x) ∧ (∀ x ∈ F, A x ↔ Red (M.L x a)) ∧
        (∀ x ∈ F, B x ↔ Red (M.L x b)) ∧ (∀ x ∈ F, C x ↔ Red (M.L x c)) := by
  classical
  by_contra no
  push Not at no
  choose a b c freshA freshB freshC red fail using
    fun D : Finset X ↦ no (F ∪ D) Finset.subset_union_left
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  have large (T : Finset X) : ∀ᶠ D in f, T ⊆ D :=
    (eventually_ge_atTop T).filter_mono (Ultrafilter.of_le _)
  have take (p : Finset X → X) (out : ∀ D, p D ∉ F ∪ D) :
      ∃ A, Rich M A ∧ ∀ T : Finset X, ∀ᶠ D in f, ∀ x ∈ T, A x ↔ Red (M.L x (p D)) := by
    let A := fun x ↦ ∀ᶠ D in f, Red (M.L x (p D))
    have agree (T : Finset X) : ∀ᶠ D in f, ∀ x ∈ T, A x ↔ Red (M.L x (p D)) := by
      apply (eventually_all_finset T).mpr
      intro x _
      by_cases r : A x
      · exact Eventually.mono (show ∀ᶠ D in f, Red (M.L x (p D)) from r)
          (fun _ h ↦ iff_of_true r h)
      · have n : ∀ᶠ D in f, ¬ Red (M.L x (p D)) :=
          Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp r)
        exact n.mono fun _ h ↦ iff_of_false r h
    refine ⟨A,fun T ↦ ?_,agree⟩
    obtain ⟨D,sub,e⟩ := ((large T).and (agree T)).exists
    exact ⟨p D,fun h ↦ out D (Finset.mem_union_right _ (sub h)),fun x hx ↦ (e x hx).mp⟩
  obtain ⟨A,ra,ea⟩ := take a freshA
  obtain ⟨B,rb,eb⟩ := take b freshB
  obtain ⟨C,rc,ec⟩ := take c freshC
  have together (T) := (large T).and ((ea T).and ((eb T).and (ec T)))
  have cov (x) : A x ∨ B x ∨ C x := by
    obtain ⟨D,sub,e,g,h⟩ := (together {x}).exists
    have mem := Finset.mem_singleton_self x
    rw [e x mem,g x mem,h x mem]
    exact red D x (Finset.mem_union_right _ (sub mem))
  obtain ⟨D,_,e,g,h⟩ := (together F).exists
  obtain ⟨x,hx,bad⟩ := fail D A B C ra rb rc cov e g
  rw [h x hx] at bad
  tauto

/-- At most one pair of classes can have an intersection of size ≥ 2. -/
def SparseOverlaps (A B C : X → Prop) :=
  (SmallMeet A B ∧ SmallMeet A C) ∨ (SmallMeet B A ∧ SmallMeet B C) ∨
    (SmallMeet C A ∧ SmallMeet C B)

include priv in
theorem privateTest (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ a b c, a ∉ G → b ∉ G → c ∉ G →
      (∀ x ∈ G, Red (M.L x a) ∨ Red (M.L x b) ∨ Red (M.L x c)) →
      StarForest M (Trace M F a) ∧ StarForest M (Trace M F b) ∧ StarForest M (Trace M F c) ∧
        SparseOverlaps (Trace M F a) (Trace M F b) (Trace M F c) := by
  obtain ⟨G,fg,test⟩ := coverTest M F
  refine ⟨G,fg,fun a b c oa ob oc cov ↦ ?_⟩
  obtain ⟨A,B,C,ra,rb,rc,all,ea,eb,ec⟩ := test a b c oa ob oc cov
  have sub {P : X → Prop} {z} (e : ∀ x ∈ F, P x ↔ Red (M.L x z))
      {x} (t : Trace M F z x) := (e x t.1).mpr t.2
  have star {P : X → Prop} {z} (r : Rich M P) (e : ∀ x ∈ F, P x ↔ Red (M.L x z)) :
      StarForest M (Trace M F z) := by
    intro x y px py xy
    exact (starOfRich M priv r x y (sub e px) (sub e py) xy).imp
      (fun f t ht ↦ f t (sub e ht)) (fun f t ht ↦ f t (sub e ht))
  have small {P Q : X → Prop} {z w} (e : ∀ x ∈ F, P x ↔ Red (M.L x z))
      (g : ∀ x ∈ F, Q x ↔ Red (M.L x w)) (s : SmallMeet P Q) :
      SmallMeet (Trace M F z) (Trace M F w) :=
    fun x y p q u v ↦ s x y (sub e p) (sub g q) (sub e u) (sub g v)
  refine ⟨star ra ea,star rb eb,star rc ec,?_⟩
  rcases sparseCover M priv ra rb rc all with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
  · exact .inl ⟨small ea eb x,small ea ec y⟩
  · exact .inr (.inl ⟨small eb ea x,small eb ec y⟩)
  · exact .inr (.inr ⟨small ec ea x,small ec eb y⟩)

/-- Either there is a red triangle admitting alternative completions on
all three sides, or arbitrarily large finite exclusions still allow the
private grid in the original catalog network. -/
theorem catalogPrivateGrid {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    (∃ x y z, Red (R.L x y) ∧ Page R x y z ∧ ¬ Private R x y z ∧
      ¬ Private R x z y ∧ ¬ Private R y z x) ∨ ∀ E : Finset X, PrivateGrid R E := by
  classical
  have : Nonempty X := ⟨root⟩
  by_cases h : PrivateTriangles (sound.repOfNetwork sat)
  · exact .inr (privateGrid _ h)
  · unfold PrivateTriangles at h
    push Not at h
    exact .inl h

end RACatalog.S0N2.RA79
