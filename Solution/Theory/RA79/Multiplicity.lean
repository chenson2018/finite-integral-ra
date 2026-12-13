/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Aligned

/-!
# Multiple common red neighbours at a return in 79₈₃

Suppose an old point sees the middle point and either extreme in red.
Each of these two edges then has arbitrarily many common red neighbours
on sufficiently large tests. This constrains every triangle through either
edge, even when the other vertex of that triangle is outside the test.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X)

/-- Each signed neighbourhood escapes either blue side of a partition
outside any prescribed finite set. -/
theorem Partition.escape {M : code.Rep X} (P : Partition M) (E : Finset X)
    (x : X) {d : ℕ} (rd : Red d) :
    (∃ y ∉ E, M.L x y = d ∧ ¬ P.H y) ∧ (∃ z ∉ E, M.L x z = d ∧ ¬ P.L z) := by
  classical
  have : Nonempty X := ⟨x⟩
  obtain ⟨l,h,ll,hh,_,lo,hi⟩ := P.extremes (insert x E)
  have ne {b : ℕ} {t} (blue : b = 3 ∨ b = 4) (ht : Red (M.L x t) ∨ M.L x t = b) :
      x ≠ t := by
    rintro rfl
    rw [M.L_self] at ht
    unfold Red at ht
    omega
  obtain ⟨y,xy,ly⟩ := bracket M rd (.inr rfl) (ne (.inr rfl) (lo x (by simp)))
  obtain ⟨z,xz,hz⟩ := bracket M rd (.inl rfl) (ne (.inl rfl) (hi x (by simp)))
  have yl := flip M (.inr rfl) ly
  refine ⟨⟨y,fun e ↦ ?_,xy,fun a ↦ P.cut y l a ll yl⟩,
    z,fun e ↦ ?_,xz,fun a ↦ P.cut h z hh a hz⟩
  · have := lo y (by simp [e])
    unfold Red at this
    omega
  · have := hi z (by simp [e])
    have := flip M (.inl rfl) hz
    unfold Red at *
    omega

/-- Count common red neighbours with a specified sign at the first
endpoint. This also applies when the two endpoints are blue. -/
def Many (x y : X) (d : ℕ) (G : Finset X) (n : ℕ) :=
  ∃ J : Finset X, J ⊆ G ∧ J.card = n ∧ ∀ z ∈ J, M.L x z = d ∧ Red (M.L y z)

private theorem manyOutside (x : X) {d b : ℕ} (rd : Red d) (blue : b = 3 ∨ b = 4)
    (n : ℕ) :
    ∃ G : Finset X, ∀ l h w, Return M G l h w →
      ∃ J : Finset X, J ⊆ G ∧ J.card = n ∧ ∀ z ∈ J, M.L x z = d ∧ M.L z w ≠ b := by
  classical
  have : Nonempty X := ⟨x⟩
  by_contra! no
  choose l h w ret fail using no
  obtain ⟨P,hit⟩ := frameOfReturns M l h w ret
  have inf : Set.Infinite {z | M.L x z = d ∧ P.f z ≠ b} := by
    intro fin
    obtain ⟨⟨y,oy,xy,ny⟩,z,oz,xz,nz⟩ := P.forward.escape fin.toFinset x rd
    rcases blue with rfl | rfl
    · exact oz (fin.mem_toFinset.mpr ⟨xz,nz⟩)
    · exact oy (fin.mem_toFinset.mpr ⟨xy,ny⟩)
  obtain ⟨J,sub,size⟩ := inf.exists_subset_card_eq n
  obtain ⟨D,inc,eq⟩ := hit J
  obtain ⟨z,hz,bad⟩ := fail D J inc size
  exact (sub hz).2 ((eq z hz).symm.trans (bad (sub hz).1))

private theorem manySigns (F : Finset X) (n : ℕ) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ l h w, Return M G l h w → ∀ x ∈ F,
      ∀ d, Red d → ∀ b, b = 3 ∨ b = 4 →
      ∃ J : Finset X, J ⊆ G ∧ J.card = n ∧ ∀ z ∈ J, M.L x z = d ∧ M.L z w ≠ b := by
  classical
  let T := {d : ℕ // Red d}
  let B := {b : ℕ // b = 3 ∨ b = 4}
  have : Finite T := Set.finite_coe_iff.mpr (show Set.Finite {d | Red d} from
    (Set.finite_singleton 1).union (Set.finite_singleton 2))
  have : Finite B := Set.finite_coe_iff.mpr (show Set.Finite {b : ℕ | b = 3 ∨ b = 4} from
    (Set.finite_singleton 3).union (Set.finite_singleton 4))
  let I := (↥F × T × B)
  let := Fintype.ofFinite I
  choose A test using fun i : I ↦ manyOutside M i.1.val i.2.1.property i.2.2.property n
  let G := F ∪ Finset.univ.biUnion A
  refine ⟨G,Finset.subset_union_left,fun l h w r x fx d rd b blue ↦ ?_⟩
  let i : I := (⟨x,fx⟩,⟨d,rd⟩,⟨b,blue⟩)
  have inc : A i ⊆ G := fun t e ↦ Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,e⟩)
  obtain ⟨J,s,c,p⟩ := test i l h w
    ⟨r.edge,r.up,r.down,fun _ e ↦ r.low _ (inc e),fun _ e ↦ r.high _ (inc e)⟩
  exact ⟨J,s.trans inc,c,p⟩

/-- Multiple contacts transfer in both directions between the middle
and each extreme. -/
theorem multipleContacts (F : Finset X) (n : ℕ) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ l h w, Return M G l h w → ∀ x ∈ F,
      (Red (M.L x l) → Many M x w (M.L x l) G n) ∧
      (Red (M.L x h) → Many M x w (M.L x h) G n) ∧
      (Red (M.L x w) → Many M x l (M.L x w) G n ∧ Many M x h (M.L x w) G n) := by
  obtain ⟨G,s,test⟩ := manySigns M F n
  refine ⟨G,s,fun l h w r x fx ↦ ?_⟩
  have useSign {u v b} (ru : Red (M.L x u)) (blue : b = 3 ∨ b = 4)
      (force : ∀ z ∈ G, M.L z w ≠ b → ¬ Red (M.L z u) → Red (M.L z v)) :
      Many M x v (M.L x u) G n := by
    obtain ⟨J,inc,c,e⟩ := test l h w r x fx _ ru b blue
    refine ⟨J,inc,c,fun z hz ↦ ?_⟩
    obtain ⟨xz,ne⟩ := e z hz
    exact ⟨xz,reverseRed M (force z (inc hz) ne (comparable M ru xz rfl))⟩
  have cases' {z} (gz : z ∈ G) (nr : ¬ Red (M.L z w)) : M.L z w = 3 ∨ M.L z w = 4 := by
    have lt : M.L z w < 5 := M.lt _ _
    have ne : M.L z w ≠ 0 := by
      intro e
      have := r.high z gz
      rw [(M.eq_zero_iff _ _).mp e,flip M (.inl rfl) r.up] at this
      unfold Red at this
      omega
    unfold Red at nr
    omega
  refine ⟨fun t ↦ useSign t (.inr rfl) ?_,fun t ↦ useSign t (.inl rfl) ?_,
    fun t ↦ ⟨useSign t (.inr rfl) ?_,useSign t (.inl rfl) ?_⟩⟩
  · exact fun _ e n a ↦ of_not_not fun b ↦ a ((r.sides e).1 ((cases' e b).resolve_right n))
  · exact fun _ e n a ↦ of_not_not fun b ↦ a ((r.sides e).2 ((cases' e b).resolve_left n))
  · exact fun _ e n a ↦ (r.sides e).1 ((cases' e a).resolve_right n)
  · exact fun _ e n a ↦ (r.sides e).2 ((cases' e a).resolve_left n)

/-- Every point of A has a neighbour of either prescribed sign in B. -/
def FullInto (A B : X → Prop) :=
  ∀ x, A x → ∀ d, Red d → ∃ y, B y ∧ M.L x y = d

/-- If the wall is a star forest, one fixed side receives both signs
from every point of the wall. -/
theorem Partition.fullSide {M : code.Rep X} (P : Partition M) (star : StarForest M P.W) :
    FullInto M P.W P.L ∨ FullInto M P.W P.H := by
  classical
  unfold FullInto
  by_contra! n
  obtain ⟨⟨x,wx,d,rd,dx⟩,y,wy,e,re,ey⟩ := n
  have manyX (t : X) : ∃ z, P.W z ∧ Red (M.L x z) ∧ z ≠ t := by
    obtain ⟨z,o,xz,h⟩ := (P.escape {t} x rd).1
    exact ⟨z,((P.cover z).resolve_left (fun l ↦ dx z l xz)).resolve_left h,
      xz.symm ▸ rd,fun a ↦ o (by simp [a])⟩
  have manyY (t : X) : ∃ z, P.W z ∧ Red (M.L y z) ∧ z ≠ t := by
    obtain ⟨z,o,yz,l⟩ := (P.escape {t} y re).2
    exact ⟨z,((P.cover z).resolve_left l).resolve_left (fun h ↦ ey z h yz),
      yz.symm ▸ re,fun a ↦ o (by simp [a])⟩
  have ne : x ≠ y := by
    rintro rfl
    by_cases same : d = e
    · apply P.noWall x
      refine ⟨d,rd,fun t xt ↦ ?_⟩
      exact ((P.cover t).resolve_left (fun l ↦ dx t l xt)).resolve_left
        (fun h ↦ ey t h (xt.trans same))
    obtain ⟨a,ra,miss⟩ := P.wall x wx
    have alt : a = d ∨ a = e := by unfold Red at *; omega
    rcases alt with rfl | rfl
    · exact P.noHigh x ⟨a,rd,fun t xt ↦ ((P.cover t).resolve_left
        (fun l ↦ dx t l xt)).resolve_right (fun w ↦ miss t w xt)⟩
    · exact P.noLow x ⟨a,re,fun t xt ↦ (P.cover t).resolve_right
        (fun q ↦ q.elim (fun h ↦ ey t h xt) (fun w ↦ miss t w xt))⟩
  have nr : ¬ Red (M.L x y) := by
    intro r
    rcases star x y wx wy r with leaf | leaf
    · obtain ⟨z,wz,t,nz⟩ := manyX y
      exact nz (leaf z wz t)
    · obtain ⟨z,wz,t,nz⟩ := manyY x
      exact nz (leaf z wz t)
  have nz := mt (M.eq_zero_iff _ _).mp ne
  have lt : M.L x y < 5 := M.lt _ _
  have blue : M.L x y = 3 ∨ M.L x y = 4 := by unfold Red at nr; omega
  have dl : d < code.k := by change d < 5; unfold Red at rd; omega
  have el : e < code.k := by change e < 5; unfold Red at re; omega
  obtain ⟨z,xz,zy⟩ := M.wit x y d (code.conv e) dl (sound.lawful.conv_lt el)
    (by rcases blue with b | b <;> rw [b] <;> rcases rd with rfl | rfl <;>
      rcases re with rfl | rfl <;> decide)
  have yz : M.L y z = e := by rw [M.L_conv sound.lawful z y,zy,sound.lawful.conv_conv el]
  have wz := ((P.cover z).resolve_left (fun l ↦ dx z l xz)).resolve_left (fun h ↦ ey z h yz)
  rcases star x z wx wz (xz.symm ▸ rd) with leaf | leaf
  · obtain ⟨u,wu,t,nu⟩ := manyX z
    exact nu (leaf u wu t)
  · exact ne (leaf y wy (reverseRed M (yz.symm ▸ re))).symm

/-- A finite sample can be enlarged so that one extreme misses every
middle contact of the sample. The choice may depend on the return. -/
theorem privateSeparation (priv : PrivateTriangles M) (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ l h w, Return M G l h w →
      (∀ x ∈ F, Red (M.L x w) → M.L x l = 4) ∨
      (∀ x ∈ F, Red (M.L x w) → M.L x h = 3) := by
  classical
  by_cases empty : IsEmpty X
  · exact ⟨F,Finset.Subset.refl F,fun x ↦ isEmptyElim x⟩
  have : Nonempty X := not_isEmpty_iff.mp empty
  by_contra! no
  choose l h w spec bad using fun T : Finset X ↦ no (F ∪ T) Finset.subset_union_left
  have ret (T) : Return M T (l T) (h T) (w T) :=
    ⟨(spec T).edge,(spec T).up,(spec T).down,
      fun _ e ↦ (spec T).low _ (Finset.mem_union_right _ e),
      fun _ e ↦ (spec T).high _ (Finset.mem_union_right _ e)⟩
  obtain ⟨P,hit⟩ := frameOfReturns M l h w ret
  have rule {b : ℕ} (full : FullInto M P.W (fun y ↦ P.f y = b)) :
      ∃ D, ∀ x ∈ F, Red (M.L x (w D)) → ∀ d, Red d →
        ∃ y ∈ D, M.L x y = d ∧ M.L y (w D) = b := by
    have pick (x) (d) (rd : Red d) : ∃ y, P.W x → M.L x y = d ∧ P.f y = b := by
      by_cases a : P.W x
      · obtain ⟨y,u,v⟩ := full x a d rd
        exact ⟨y,fun _ ↦ ⟨v,u⟩⟩
      · exact ⟨x,fun t ↦ (a t).elim⟩
    choose u a using fun x ↦ pick x 1 (.inl rfl)
    choose v c using fun x ↦ pick x 2 (.inr rfl)
    let T := F ∪ F.image u ∪ F.image v
    obtain ⟨D,sub,eq⟩ := hit T
    refine ⟨D,fun x fx r d rd ↦ ?_⟩
    rw [eq x (by simp [T,fx])] at r
    have wx : P.W x := by
      rcases P.forward.cover x with i | i | i
      · change P.f x = 3 at i
        unfold Red at r
        omega
      · change P.f x = 4 at i
        unfold Red at r
        omega
      · exact i
    rcases rd with rfl | rfl
    · have m : u x ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ fx))
      exact ⟨_,sub m,(a x wx).1,(eq _ m).trans (a x wx).2⟩
    · have m : v x ∈ T := Finset.mem_union_right _ (Finset.mem_image_of_mem _ fx)
      exact ⟨_,sub m,(c x wx).1,(eq _ m).trans (c x wx).2⟩
  rcases P.forward.fullSide (starOfRich M priv P.richW) with left | right
  · obtain ⟨D,t⟩ := rule (b := 3) left
    obtain ⟨x,fx,r,n⟩ := (bad D).1
    have xl := ((spec D).low x (Finset.mem_union_left _ fx)).resolve_right n
    obtain ⟨y,dy,xy,yw⟩ := t x fx r _ xl
    exact comparable M xl xy rfl (((ret D).sides dy).1 yw)
  · obtain ⟨D,t⟩ := rule (b := 4) right
    obtain ⟨x,fx,r,n⟩ := (bad D).2
    have xh := ((spec D).high x (Finset.mem_union_left _ fx)).resolve_right n
    obtain ⟨y,dy,xy,yw⟩ := t x fx r _ xh
    exact comparable M xh xy rfl (((ret D).sides dy).2 yw)

/-- The role neighbourhoods with a common old point. -/
def MeetOn (F : Finset X) (a b : X) :=
  ∃ x ∈ F, Red (M.L x a) ∧ Red (M.L x b)

private theorem Many.alternative {x y d G} (m : Many M x y d G 2) (rd : Red d) (z : X) :
    ¬ Private M x y z := by
  obtain ⟨J,_,c,p⟩ := m
  intro unique
  have sub : J ⊆ ({z} : Finset X) := by
    intro u hu
    obtain ⟨xu,yu⟩ := p u hu
    exact Finset.mem_singleton.mpr (unique u ⟨xu.symm ▸ rd,yu⟩)
  have := Finset.card_le_card sub
  rw [Finset.card_singleton] at this
  omega

private def Bridges (F E : Finset X) :=
  ∀ x ∈ F, ∀ y ∈ F, (M.L x y = 3 ∨ M.L x y = 4) → ∀ d e, Red d → Red e →
    ∃ z ∈ E, M.L x z = d ∧ M.L y z = e

private theorem bridgeSet (F : Finset X) : ∃ E : Finset X, F ⊆ E ∧ Bridges M F E := by
  classical
  let I := ↥F × ↥F × Fin 5 × Fin 5
  have one (i : I) : ∃ z, (M.L i.1 i.2.1 = 3 ∨ M.L i.1 i.2.1 = 4) →
      Red i.2.2.1.val → Red i.2.2.2.val →
      M.L i.1 z = i.2.2.1 ∧ M.L i.2.1 z = i.2.2.2 := by
    let x := i.1.val
    let y := i.2.1.val
    let d := i.2.2.1.val
    let e := i.2.2.2.val
    by_cases h : (M.L x y = 3 ∨ M.L x y = 4) ∧ Red d ∧ Red e
    · obtain ⟨b,rd,re⟩ := h
      have el : e < code.k := i.2.2.2.isLt
      have valid : code.cyc d (code.conv e) (M.L x y) = true := by
        rcases b with a | a <;> rw [a] <;> rcases rd with r | r <;> rw [r] <;>
          rcases re with t | t <;> rw [t] <;> decide
      obtain ⟨z,xz,zy⟩ := M.wit x y d (code.conv e) i.2.2.1.isLt
        (sound.lawful.conv_lt el) valid
      have yz : M.L y z = e := by rw [M.L_conv sound.lawful z y,zy,sound.lawful.conv_conv el]
      exact ⟨z,fun _ _ _ ↦ ⟨xz,yz⟩⟩
    exact ⟨x,fun a b c ↦ (h ⟨a,b,c⟩).elim⟩
  choose z good using one
  refine ⟨F ∪ Finset.univ.image z,Finset.subset_union_left,fun x fx y fy b d e rd re ↦ ?_⟩
  let i : I := (⟨x,fx⟩,⟨y,fy⟩,⟨d,by unfold Red at rd; omega⟩,⟨e,by unfold Red at re; omega⟩)
  exact ⟨z i,Finset.mem_union_right _ (Finset.mem_image_of_mem z (Finset.mem_univ i)),
    good i b rd re⟩

/-- An old point x common to the two extremes has an alternative on
each spoke supplied by the opposite extreme. A second point y shared
with the middle would force two centres in the same star. -/
private theorem forbidPair (priv : PrivateTriangles M) {F E : Finset X}
    (sub : F ⊆ E) (bridges : Bridges M F E) {a b c : X} (ab : Red (M.L a b))
    (out : b ∉ E) (dis : ¬ MeetOn M F b c)
    (cover : ∀ z ∈ E, Red (M.L z a) ∨ Red (M.L z b) ∨ Red (M.L z c))
    (alt : ∀ x ∈ E, ∀ z ∈ E, Red (M.L x a) → Red (M.L z a) → ¬ Private M x z a)
    (many : ∀ y ∈ F, Red (M.L y c) → ∀ t, ¬ Private M y a t)
    (first : MeetOn M F a b) (second : MeetOn M F a c) : False := by
  obtain ⟨x,fx,xa,xb⟩ := first
  obtain ⟨y,fy,ya,yc⟩ := second
  have ne : x ≠ y := by rintro rfl; exact dis ⟨x,fx,xb,yc⟩
  have leaf {z} (ez : z ∈ E) (za : Red (M.L z a)) (xz : Red (M.L x z)) :
      Private M z a x := by
    rcases priv x z a xz ⟨xa,za⟩ with t | t | t
    · exact (alt x (sub fx) z ez xa za t).elim
    · exact (out ((t b ⟨xb,ab⟩).symm ▸ ez)).elim
    · exact t
  have nr : ¬ Red (M.L x y) := fun r ↦ many y fy yc x (leaf (sub fy) ya r)
  have nz := mt (M.eq_zero_iff x y).mp ne
  have lt : M.L x y < 5 := M.lt _ _
  obtain ⟨z,ez,xz,yz⟩ := bridges x fx y fy (by unfold Red at nr; omega) _ _ xb yc
  have za := (cover z ez).resolve_right (fun t ↦ t.elim
    (comparable M xb xz rfl) (comparable M yc yz rfl))
  exact ne (leaf ez za (xz.symm ▸ xb) y
    ⟨reverseRed M (yz.symm ▸ yc),reverseRed M ya⟩).symm

/-- At most one of the three pairs has *any* common point on the
sample. Which pair it is can depend on the return. -/
theorem privatePattern (priv : PrivateTriangles M) (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ l h w, Return M G l h w →
      (¬ MeetOn M F l w ∧ ¬ MeetOn M F h w) ∨
      (¬ MeetOn M F l h ∧ ¬ MeetOn M F h w) ∨
      (¬ MeetOn M F l h ∧ ¬ MeetOn M F l w) := by
  classical
  obtain ⟨E,fe,bridges⟩ := bridgeSet M F
  obtain ⟨A,ea,rich⟩ := coverTest M E
  obtain ⟨B,_,sep⟩ := privateSeparation M priv F
  obtain ⟨C,_,many⟩ := multipleContacts M F 2
  let G := A ∪ B ∪ C
  have ag : A ⊆ G := fun _ e ↦ by simp [G,e]
  have eg := ea.trans ag
  refine ⟨G,fe.trans eg,fun l h w r ↦ ?_⟩
  have sub {T} (s : T ⊆ G) : Return M T l h w :=
    ⟨r.edge,r.up,r.down,fun _ e ↦ r.low _ (s e),fun _ e ↦ r.high _ (s e)⟩
  have ol : l ∉ G := by
    intro a
    have := r.low l a
    rw [M.L_self] at this
    unfold Red at this
    omega
  have oh : h ∉ G := by
    intro a
    have := r.high h a
    rw [M.L_self] at this
    unfold Red at this
    omega
  have ow : w ∉ G := by
    intro a
    have := r.high w a
    rw [flip M (.inl rfl) r.up] at this
    unfold Red at this
    omega
  have cov (z) (gz : z ∈ G) : Red (M.L z l) ∨ Red (M.L z h) ∨ Red (M.L z w) := by
    have lt : M.L z w < 5 := M.lt _ _
    have nz := mt (M.eq_zero_iff z w).mp (fun e ↦ ow (e ▸ gz))
    have := r.sides gz
    unfold Red at *
    omega
  obtain ⟨L,H,_,rl,rh,_,_,el,eh,_⟩ := rich l h w (mt (@ag _) ol) (mt (@ag _) oh)
    (mt (@ag _) ow) (fun z a ↦ cov z (ag a))
  have alt {P : X → Prop} {u} (rp : Rich M P)
      (eq : ∀ x ∈ E, P x ↔ Red (M.L x u)) (x) (ex : x ∈ E) (z) (ez : z ∈ E)
      (rx : Red (M.L x u)) (rz : Red (M.L z u)) : ¬ Private M x z u := by
    intro unique
    obtain ⟨y,o,t⟩ := rp {x,z,u}
    have e := unique y ⟨t x (by simp) ((eq x ex).mpr rx),t z (by simp) ((eq z ez).mpr rz)⟩
    exact o (by simp [e])
  have m := many l h w (sub (T := C) Finset.subset_union_right)
  have split : ¬ MeetOn M F l w ∨ ¬ MeetOn M F h w := by
    rcases sep l h w (sub (T := B) (fun _ e ↦ by simp [G,e])) with a | b
    · left
      rintro ⟨x,fx,r1,r2⟩
      have := a x fx r2
      unfold Red at r1
      omega
    · right
      rintro ⟨x,fx,r1,r2⟩
      have := b x fx r2
      unfold Red at r1
      omega
  by_cases both : MeetOn M F l h
  · left
    rcases split with a | b
    · obtain ⟨x,fx,xl,xh⟩ := both
      refine ⟨a,fun t ↦ forbidPair M priv fe bridges (reverseRed M r.edge)
        (mt (@eg _) ol) a ?_ (alt rh eh) ?_ ⟨x,fx,xh,xl⟩ t⟩
      · intro z ez
        have := cov z (eg ez)
        tauto
      · exact fun y fy yw ↦ Many.alternative M ((m y fy).2.2 yw).2 yw
    · refine ⟨fun t ↦ forbidPair M priv fe bridges r.edge (mt (@eg _) oh) b
        (fun z ez ↦ cov z (eg ez)) (alt rl el) ?_ both t,b⟩
      exact fun y fy yw ↦ Many.alternative M ((m y fy).2.2 yw).1 yw
  · exact .inr (split.symm.imp (And.intro both) (And.intro both))

/-- In the private case, one extreme sees exactly the corresponding
blue side of the middle point in red. -/
theorem privateExactSide (priv : PrivateTriangles M) (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ l h w, Return M G l h w →
      (∀ x ∈ F, Red (M.L x l) ↔ M.L x w = 3) ∨
      (∀ x ∈ F, Red (M.L x h) ↔ M.L x w = 4) := by
  classical
  obtain ⟨A,fa,pattern⟩ := privatePattern M priv F
  obtain ⟨B,_,unique⟩ := privateReturn priv F
  have inc := fa.trans (Finset.subset_union_left (s₁ := A) (s₂ := B))
  refine ⟨A ∪ B,inc,fun l h w r ↦ ?_⟩
  have sub {T} (s : T ⊆ A ∪ B) : Return M T l h w :=
    ⟨r.edge,r.up,r.down,fun _ e ↦ r.low _ (s e),fun _ e ↦ r.high _ (s e)⟩
  have shape := pattern l h w (sub Finset.subset_union_left)
  have single := unique l h w (sub Finset.subset_union_right)
  by_contra! no
  obtain ⟨⟨x,fx,u⟩,y,fy,v⟩ := no
  obtain ⟨xl,nx⟩ := u.resolve_right (fun e ↦ e.1 ((r.sides (inc fx)).1 e.2))
  obtain ⟨yh,ny⟩ := v.resolve_right (fun e ↦ e.1 ((r.sides (inc fy)).2 e.2))
  have label {z} (fz : z ∈ F) : Red (M.L z w) ∨ M.L z w = 3 ∨ M.L z w = 4 := by
    have lt : M.L z w < 5 := M.lt _ _
    have nz : M.L z w ≠ 0 := by
      intro e
      have := r.high z (inc fz)
      rw [(M.eq_zero_iff _ _).mp e,flip M (.inl rfl) r.up] at this
      unfold Red at this
      omega
    unfold Red
    omega
  rcases label fx with xw | t | xw
  · have a : MeetOn M F l w := ⟨x,fx,xl,xw⟩
    rcases label fy with yw | yw | t
    · have b : MeetOn M F h w := ⟨y,fy,yh,yw⟩
      tauto
    · have b : MeetOn M F l h := ⟨y,fy,(r.sides (inc fy)).1 yw,yh⟩
      tauto
    · exact ny t
  · exact nx t
  have xh := (r.sides (inc fx)).2 xw
  have both : MeetOn M F l h := ⟨x,fx,xl,xh⟩
  have yw : M.L y w = 3 := ((label fy).resolve_left (fun e ↦ by
    have b : MeetOn M F h w := ⟨y,fy,yh,e⟩
    tauto)).resolve_right ny
  have eq := single x fx ⟨reverseRed M xl,reverseRed M xh⟩ y
    ⟨reverseRed M ((r.sides (inc fy)).1 yw),reverseRed M yh⟩
  exact nx (eq ▸ yw)

end RACatalog.S0N2.RA79
