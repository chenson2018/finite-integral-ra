/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Multiplicity
public import Solution.Theory.RA79.Dominating
public import Solution.Theory.RA79.Biclique

/-!
# Families of separating classes for 79₈₃
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X)

/-- Every signed neighbourhood meets the union of the walls infinitely
often, provided that only finitely many points are below all the cuts. -/
theorem wallUnion {ι : Type*} [Finite ι] (P : ι → Partition M)
    (small : Set.Finite {y | ∀ i, (P i).L y}) (x : X) {d : ℕ} (rd : Red d) :
    Set.Infinite {y | M.L x y = d ∧ ∃ i, (P i).W y} := by
  classical
  intro fin
  let := Fintype.ofFinite ι
  choose t out sign nh using fun i ↦ ((P i).escape fin.toFinset x rd).1
  let F := small.toFinset ∪ fin.toFinset ∪ Finset.univ.image t
  obtain ⟨y,xy,low⟩ := extreme M rd (.inr rfl) x F
  have fresh : y ∉ F := by
    intro e
    have := low _ e
    rw [M.L_self] at this
    unfold Red at this
    omega
  apply fresh
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (small.mem_toFinset.mpr ?_))
  intro i
  have lt : (P i).L (t i) := ((P i).cover _).resolve_right fun a ↦
    out i (fin.mem_toFinset.mpr ⟨sign i,i,a.resolve_left (nh i)⟩)
  have ty := (low _ (show t i ∈ F by simp [F])).resolve_left (comparable M rd (sign i) xy)
  exact ((P i).cover _).resolve_right fun a ↦ fresh (Finset.mem_union_left _
    (Finset.mem_union_right _ (fin.mem_toFinset.mpr ⟨xy,i,a.resolve_left
      (fun h ↦ (P i).cut _ _ h lt (flip M (.inr rfl) ty))⟩)))

/-- Choose the lower extreme in a specified signed neighbourhood. The
lower side of the resulting cut avoids that entire neighbourhood. -/
theorem avoidSign (x : X) {d : ℕ} (rd : Red d) :
    ∃ P : Frame M, ∀ y, M.L x y = d → ¬ P.forward.L y := by
  classical
  have : Nonempty X := ⟨x⟩
  choose l h w ret lab _ using returns M x rd (.inl rfl)
  obtain ⟨P,hit⟩ := frameOfReturns M l h w ret
  refine ⟨P,fun y xy ly ↦ ?_⟩
  obtain ⟨D,sub,e⟩ := hit {y}
  have m := Finset.mem_singleton_self y
  exact comparable M rd xy (lab D) (((ret D).sides (sub m)).1 ((e _ m).trans ly))

/-- A fixed finite family works for all vertices and both signs. -/
theorem finiteWalls [Nonempty X] :
    ∃ S : Finset (Frame M), (∀ x, ∃ P ∈ S, ¬ P.forward.L x) ∧
      ∀ x d, Red d → Set.Infinite {y | M.L x y = d ∧ ∃ P ∈ S, P.W y} := by
  classical
  obtain ⟨F,_,dom⟩ := dominatingAway M ∅
  choose P p using fun x ↦ avoidSign M x (.inl rfl)
  choose Q q using fun x ↦ avoidSign M x (.inr rfl)
  let S := F.image P ∪ F.image Q
  have skip (x) : ∃ A ∈ S, ¬ A.forward.L x := by
    obtain ⟨y,fy,xy⟩ := dom x
    rcases reverseRed M xy with e | e
    · exact ⟨P y,Finset.mem_union_left _ (Finset.mem_image_of_mem _ fy),p y x e⟩
    · exact ⟨Q y,Finset.mem_union_right _ (Finset.mem_image_of_mem _ fy),q y x e⟩
  have small : Set.Finite {y | ∀ i : ↥S, i.val.forward.L y} := by
    apply Set.finite_empty.subset
    intro x all
    obtain ⟨A,a,n⟩ := skip x
    exact (n (all ⟨A,a⟩)).elim
  refine ⟨S,skip,fun x d rd ↦ ?_⟩
  apply (wallUnion M (fun i : ↥S ↦ i.val.forward) small x rd).mono
  rintro y ⟨xy,i,w⟩
  exact ⟨xy,i.val,i.property,w⟩

/-- Outside the nested case every frame can serve as the first member
of a two-frame family with the same signed contact property. -/
theorem Frame.twoWalls {M : code.Rep X} [Nonempty X] (P : Frame M) (none : ¬ Nested M) :
    ∃ Q : Frame M, P.forward.Follows Q.forward ∧
      ∀ x d, Red d → Set.Infinite {y | M.L x y = d ∧ (P.W y ∨ Q.W y)} := by
  classical
  obtain ⟨Q,f⟩ := P.forward.successor
  have small := overlap M none (P.colourRich (.inl rfl)) f.1
  let R (i : Bool) := if i then P.forward else Q.forward
  have both : Set.Finite {y | ∀ i, (R i).L y} :=
    small.subset (fun _ h ↦ ⟨h true,h false⟩)
  refine ⟨Q,f,fun x d rd ↦ ?_⟩
  apply (wallUnion M R both x rd).mono
  rintro y ⟨xy,i,w⟩
  cases i
  · exact ⟨xy,.inr w⟩
  · exact ⟨xy,.inl w⟩

/-- A finite number of contacts of sign d in one wall forces infinitely
many of that sign in the exclusive part of the other wall. -/
theorem otherWall {A B : X → Prop} {x : X} {d : ℕ}
    (both : Set.Infinite {y | M.L x y = d ∧ (A y ∨ B y)})
    (small : Set.Finite {y | A y ∧ M.L x y = d}) :
    Set.Infinite {y | B y ∧ ¬ A y ∧ M.L x y = d} := by
  intro fin
  apply both
  apply (small.union fin).subset
  rintro y ⟨xy,m⟩
  by_cases a : A y
  · exact .inl ⟨a,xy⟩
  · exact .inr ⟨m.resolve_left a,a,xy⟩

/-- A point of both walls has infinite internal degree in both, and
the two directions there are opposite. -/
theorem oppositeStars {A B : X → Prop} (a : Block M A) (b : Block M B)
    (both : ∀ x d, Red d → Set.Infinite {y | M.L x y = d ∧ (A y ∨ B y)})
    {x : X} (ax : A x) (bx : B x) :
    ∃ d e, Red d ∧ Red e ∧ d ≠ e ∧
      Set.Infinite {y | A y ∧ ¬ B y ∧ M.L x y = d} ∧
      Set.Infinite {y | B y ∧ ¬ A y ∧ M.L x y = e} ∧
      (∀ y, A y → Red (M.L x y) → M.L x y = d) ∧
      (∀ y, B y → Red (M.L x y) → M.L x y = e) := by
  obtain ⟨e,re,ma⟩ := a x ax
  obtain ⟨d,rd,mb⟩ := b x bx
  have r := otherWall M (both x e re)
    (Set.finite_empty.subset (fun y t ↦ (ma y t.1 t.2).elim))
  have l := otherWall M (A := B) (B := A) (x := x) (d := d)
    (by apply (both x d rd).mono; rintro y ⟨xy,m⟩; exact ⟨xy,m.symm⟩)
    (Set.finite_empty.subset (fun y t ↦ (mb y t.1 t.2).elim))
  obtain ⟨y,by',_,xy⟩ := r.nonempty
  have ne : d ≠ e := fun eq ↦ mb y by' (xy.trans eq.symm)
  refine ⟨d,e,rd,re,ne,l,r,fun z az rz ↦ ?_,fun z bz rz ↦ ?_⟩
  · have := ma z az
    unfold Red at *
    omega
  · have := mb z bz
    unfold Red at *
    omega

/-- For stars, the common centres cannot even be joined by a red
path of length two staying in the union. -/
theorem separateCentres {A B : X → Prop} (a : Block M A) (b : Block M B)
    (sa : StarForest M A) (sb : StarForest M B)
    (both : ∀ x d, Red d → Set.Infinite {y | M.L x y = d ∧ (A y ∨ B y)})
    {x y : X} (ax : A x) (bx : B x) (ay : A y) (by' : B y) (ne : x ≠ y) :
    ¬ Red (M.L x y) ∧ ∀ z, A z ∨ B z → ¬ Page M x y z := by
  classical
  obtain ⟨d,e,rd,re,nd,l,r,h,_⟩ := oppositeStars M a b both ax bx
  have leaf {C D : X → Prop} {s : ℕ} (star : StarForest M C) (cx : C x)
      (rs : Red s) (inf : Set.Infinite {z | C z ∧ ¬ D z ∧ M.L x z = s})
      (z) (cz : C z) (xz : Red (M.L x z)) :
      ∀ t, C t → Red (M.L z t) → t = x := by
    apply (star _ _ cx cz xz).resolve_left
    intro old
    obtain ⟨u,⟨cu,_,xu⟩,out⟩ := inf.exists_notMem_finset {z}
    exact out (by simp [old u cu (xu.symm ▸ rs)])
  refine ⟨fun xy ↦ ?_,fun z m p ↦ ?_⟩
  · obtain ⟨s,t,rs,_,_,inf,_⟩ := oppositeStars M a b both ay by'
    obtain ⟨u,⟨au,_,yu⟩,out⟩ := inf.exists_notMem_finset {x}
    exact out (by simp [leaf sa ax rd l y ay xy u au (yu.symm ▸ rs)])
  · rcases m with az | bz
    · exact ne (leaf sa ax rd l z az p.1 y ay (reverseRed M p.2)).symm
    · exact ne (leaf sb bx re r z bz p.1 y by' (reverseRed M p.2)).symm

/-- Points with finite red degree in the separating class. -/
def SparseAt (A : X → Prop) (x : X) :=
  Set.Finite {y | A y ∧ Red (M.L x y)}

/-- On a signed neighbourhood with finitely many points of the wall,
a sufficiently low point must lie on the lower side. -/
theorem Partition.lowSign {M : code.Rep X} (P : Partition M) {x : X}
    (sx : SparseAt M P.W x) {d : ℕ} (rd : Red d) (F : Finset X) :
    ∃ l, P.L l ∧ M.L x l = d ∧ ∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4 := by
  classical
  unfold SparseAt at sx
  obtain ⟨u,out,xu,nh⟩ := (P.escape sx.toFinset x rd).1
  have lu := (P.cover u).resolve_right fun a ↦
    out (sx.mem_toFinset.mpr ⟨a.resolve_left nh,xu.symm ▸ rd⟩)
  obtain ⟨l,xl,low⟩ := extreme M rd (.inr rfl) x (insert u (F ∪ sx.toFinset))
  have ul := (low u (by simp)).resolve_left (comparable M rd xu xl)
  have nl : ¬ P.W l := by
    intro wl
    have e := sx.mem_toFinset.mpr ⟨wl,xl.symm ▸ rd⟩
    have := low l (by simp [e])
    rw [M.L_self] at this
    unfold Red at this
    omega
  exact ⟨l,(P.cover _).resolve_right fun a ↦ P.cut _ _ (a.resolve_right nl) lu
    (flip M (.inr rfl) ul),xl,fun t e ↦ low t (by simp [e])⟩

/-- Nesting restricted to a particular class. -/
def NestedIn (A : X → Prop) :=
  ∃ T : X → Prop, (∀ x, T x → A x) ∧ Set.Infinite {x | T x} ∧ RichIn M T A

theorem thinMeet {A B : X → Prop} (thin : ¬ NestedIn M A) (r : RichIn M B A) :
    Set.Finite {x | A x ∧ B x} := by
  by_contra inf
  exact thin ⟨_,fun _ h ↦ h.1,inf,r.restrict (fun _ h ↦ h.2)⟩

/-- Separate the anchor x from all its neighbours of sign d with
finite degree on the old wall, using one new cut. -/
theorem Frame.separateSign {M : code.Rep X} (P : Frame M) (thin : ¬ NestedIn M P.forward.L)
    {x : X} (sx : SparseAt M P.W x) {d : ℕ} (rd : Red d) :
    ∃ Q : Frame M, Q.forward.L x ∧
      (∀ y, SparseAt M P.W y → ¬ Q.W y) ∧
      (∀ y, M.L x y = d → ¬ Q.forward.L y) ∧
      RichIn M Q.forward.L P.forward.L := by
  classical
  have : Nonempty X := ⟨x⟩
  choose l old lab bot using P.forward.lowSign sx rd
  choose h hl top using fun F ↦ extreme M (a := 3-d) (by unfold Red at *; omega)
    (.inl rfl) (l F) F
  have edge (F) : Red (M.L (l F) (h F)) := by rw [hl]; unfold Red at *; omega
  have xh (F) : ¬ Red (M.L x (h F)) := by
    have e : M.L (l F) x = 3-d := by
      rw [M.L_conv sound.lawful x (l F),lab]
      rcases rd with rfl | rfl <;> rfl
    exact comparable M (by unfold Red at *; omega) e (hl F)
  choose w up down using fun F ↦ middle M (.inl rfl) (reverseRed M (edge F))
  have r (F) : Return M F (l F) (h F) (w F) := ⟨edge F,up F,down F,bot F,top F⟩
  obtain ⟨Q,hit⟩ := frameOfReturns M l h w r
  have rich : RichIn M Q.forward.L P.forward.L := by
    intro F
    obtain ⟨D,sub,e⟩ := hit F
    refine ⟨_,fun a ↦ ?_,old D,fun y fy ly ↦ ((r D).sides (sub fy)).1 ((e y fy).trans ly)⟩
    have := bot D _ (sub a)
    rw [M.L_self] at this
    unfold Red at this
    omega
  have small := thinMeet M thin rich
  let R (i : Bool) := if i then P.forward else Q.forward
  have both : Set.Finite {y | ∀ i, (R i).L y} :=
    small.subset (fun _ t ↦ ⟨t true,t false⟩)
  have skip (y) (sy : SparseAt M P.W y) : ¬ Q.W y := by
    intro wy
    obtain ⟨a,ra,miss⟩ := Q.wall _ wy
    apply wallUnion M R both y ra
    apply Set.Finite.subset sy
    rintro t ⟨yt,i,wt⟩
    cases i
    · exact (miss _ wt yt).elim
    · exact ⟨wt,yt.symm ▸ ra⟩
  refine ⟨Q,?_,skip,fun y xy ly ↦ ?_,rich⟩
  · obtain ⟨D,sub,e⟩ := hit {x}
    rcases Q.forward.cover x with a | a | a
    · exact a
    · have fx := Finset.mem_singleton_self x
      exact (xh D (((r D).sides (sub fx)).2 ((e _ fx).trans a))).elim
    · exact (skip x sx a).elim
  · obtain ⟨D,sub,e⟩ := hit {y}
    have fy := Finset.mem_singleton_self y
    exact comparable M rd xy (lab D) (((r D).sides (sub fy)).1 ((e _ fy).trans ly))

/-- Blue is transitive on the points of finite red degree in the wall.
The new cut puts z below and x above. Its wall cannot contain y. -/
theorem Frame.sparseTransitive {M : code.Rep X} (P : Frame M) (thin : ¬ NestedIn M P.forward.L)
    {x y z : X} (sx : SparseAt M P.W x) (sy : SparseAt M P.W y) (sz : SparseAt M P.W z)
    (xy : M.L x y = 3) (yz : M.L y z = 3) : M.L x z = 3 := by
  apply step M (.inl rfl) xy yz
  intro xz
  obtain ⟨Q,lz,skip,avoid,_⟩ := P.separateSign thin sz (reverseRed M xz)
  have hx := ((Q.forward.cover x).resolve_left (avoid x rfl)).resolve_right (skip x sx)
  rcases Q.forward.cover y with l | h | w
  · exact Q.forward.cut _ _ hx l xy
  · exact Q.forward.cut _ _ h lz yz
  · exact skip y sy w

end RACatalog.S0N2.RA79
