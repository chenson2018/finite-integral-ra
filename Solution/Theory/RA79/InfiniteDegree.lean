/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.WallFamilies

/-!
# Infinite red degree in the wall of a frame for 79₈₃

If nesting fails and the wall is locally finite, blue is transitive on
the wall. This puts the middle of certain returns in the lower class.
The lower and middle columns then both exclude almost all old lower
points, contradicting a blue exit into the wall.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} {M : code.Rep X}

namespace Frame

variable (P : Frame M) (thin : ¬ NestedIn M P.forward.L)

/-- A fresh point of the lower class below an endpoint of a red edge
of the wall. Only the other endpoint needs finite degree. -/
theorem belowEdge {p y} (sp : SparseAt M P.W p) (py : Red (M.L p y)) (F : Finset X) :
    ∃ l, P.forward.L l ∧ M.L l y = 3 ∧ ∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4 := by
  classical
  obtain ⟨l,ll,pl,low⟩ := P.forward.lowSign sp py (insert y F)
  have yl := (low y (by simp)).resolve_left (comparable M py rfl pl)
  exact ⟨l,ll,flip M (.inr rfl) yl,fun _ e ↦ low _ (Finset.mem_insert_of_mem e)⟩

/-- If every wall point before l is also before y, a sufficiently
low l below y can be used for a return whose middle lies in L. -/
theorem inwardFrom [DecidableEq X] {y l : X} (E : Finset X)
    (trans : ∀ w z, P.W w → w ∉ E → P.W z → M.L w y = 3 → M.L y z = 3 → M.L w z = 3)
    (F : Finset X) (ll : P.forward.L l) (ly : M.L l y = 3)
    (lo : ∀ t ∈ F ∪ E, Red (M.L t l) ∨ M.L t l = 4)
    (early : ∀ t, P.W t → M.L t l = 3 → M.L t y = 3) :
    ∃ h w, Return M F l h w ∧ P.W h ∧ P.forward.L w := by
  classical
  let R := P.forward
  obtain ⟨d,rd,miss⟩ := R.low _ ll
  obtain ⟨z,lz,yz⟩ := mixed M (.inl rfl) ly rd
  have wz : P.W z := by
    rcases R.cover z with a | a | a
    · exact (miss _ a lz).elim
    · obtain ⟨t,zt,tl⟩ := middle M (.inl rfl) (reverseRed M (lz.symm ▸ rd))
      have wt := ((R.cover t).resolve_left (fun u ↦ R.cut _ _ a u zt)).resolve_left
        (fun u ↦ R.cut _ _ u ll tl)
      have ty := early t wt tl
      exfalso
      exact (show ¬ Red (M.L t y) from by unfold Red; omega)
        (diagonal M (.inl rfl) tl ly yz zt)
    · exact a
  obtain ⟨h,lh,hi⟩ := extreme M rd (.inl rfl) l (insert z F)
  have zh := (hi z (by simp)).resolve_left (comparable M rd lz lh)
  have red : Red (M.L l h) := lh.symm ▸ rd
  obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) (reverseRed M red)
  have lw : R.L w := by
    rcases R.cover w with a | a | a
    · exact a
    · exact (R.cut _ _ a ll wl).elim
    · have out : w ∉ E := by
        intro ew
        have := lo w (by simp [ew])
        have := flip M (.inl rfl) wl
        unfold Red at *
        omega
      have wz' := trans w z a out wz (early w a wl) yz
      have t := M.cyc w h z
      rw [wz',zh,flip M (.inl rfl) hw] at t
      contradiction
  have wh := ((R.cover h).resolve_left (fun a ↦ miss _ a lh)).resolve_left
    (fun a ↦ R.cut _ _ a lw hw)
  exact ⟨h,w,⟨red,hw,wl,fun _ e ↦ lo _ (by simp [e]),
    fun _ e ↦ hi _ (Finset.mem_insert_of_mem e)⟩,wh,lw⟩

private theorem inward {y : X} (sy : SparseAt M P.W y)
    (below : ∀ F : Finset X, ∃ l, P.forward.L l ∧ M.L l y = 3 ∧
      ∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4)
    (E : Finset X)
    (trans : ∀ w z, P.W w → w ∉ E → P.W z → M.L w y = 3 → M.L y z = 3 → M.L w z = 3)
    (F : Finset X) :
    ∃ l h w, Return M F l h w ∧ P.forward.L l ∧ P.W h ∧ P.forward.L w := by
  classical
  have fin := sy
  unfold SparseAt at fin
  obtain ⟨l,ll,ly,lo⟩ := below (F ∪ E ∪ fin.toFinset)
  have early (t) (wt : P.W t) (tl : M.L t l = 3) : M.L t y = 3 := by
    apply step M (.inl rfl) tl ly
    intro ty
    have := lo t (Finset.mem_union_right _ (fin.mem_toFinset.mpr ⟨wt,reverseRed M ty⟩))
    unfold Red at this
    omega
  obtain ⟨h,w,r,wh,lw⟩ := P.inwardFrom E trans F ll ly
    (fun _ m ↦ lo _ (Finset.mem_union_left _ m)) early
  exact ⟨l,h,w,r,ll,wh,lw⟩

include thin in
/-- If arbitrarily low points of L precede a sparse point y, then
there is a blue path in W through y whose endpoints are red.
The first endpoint may avoid an arbitrary finite set. -/
theorem wallPath {y : X} (sy : SparseAt M P.W y)
    (below : ∀ F : Finset X, ∃ l, P.forward.L l ∧ M.L l y = 3 ∧
      ∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4) (E : Finset X) :
    ∃ w z, P.W w ∧ w ∉ E ∧ P.W z ∧ M.L w y = 3 ∧ M.L y z = 3 ∧ Red (M.L w z) := by
  classical
  have : Nonempty X := ⟨y⟩
  by_contra! no
  have trans (w z) (a : P.W w) (o : w ∉ E) (b : P.W z)
      (wy : M.L w y = 3) (yz : M.L y z = 3) :=
    step M (.inl rfl) wy yz (no w z a o b wy yz)
  choose l h w ret old upper mid using P.inward sy below E trans
  obtain ⟨Q,hit⟩ := frameOfReturns M l h w ret
  have ll : Set.Finite {x | P.forward.L x ∧ Q.forward.L x} := by
    apply thinMeet M thin
    intro F
    obtain ⟨D,s,e⟩ := hit F
    refine ⟨_,fun t ↦ ?_,old D,fun x fx a ↦ ((ret D).sides (s fx)).1 ((e _ fx).trans a)⟩
    have := (ret D).low _ (s t)
    rw [M.L_self] at this
    unfold Red at this
    omega
  have lw : Set.Finite {x | P.forward.L x ∧ Q.W x} := by
    apply thinMeet M thin
    intro F
    obtain ⟨D,s,e⟩ := hit F
    refine ⟨_,fun t ↦ ?_,mid D,fun x fx a ↦ by rw [e _ fx]; exact Q.fw _ a⟩
    have := (ret D).high _ (s t)
    rw [flip M (.inl rfl) (ret D).up] at this
    unfold Red at this
    omega
  have ww : ¬ Q.W y := by
    intro qx
    obtain ⟨a,ra,miss⟩ := Q.wall _ qx
    let R (i : Bool) := if i then P.forward else Q.forward
    have both : Set.Finite {y | ∀ i, (R i).L y} :=
      ll.subset (fun _ t ↦ ⟨t true,t false⟩)
    apply wallUnion M R both y ra
    apply Set.Finite.subset sy
    rintro t ⟨xt,i,wt⟩
    cases i
    · exact (miss _ wt xt).elim
    · exact ⟨wt,xt.symm ▸ ra⟩
  have qy : Q.forward.L y := by
    rcases Q.forward.cover y with a | a | a
    · exact a
    · have fin := sy
      unfold SparseAt at fin
      obtain ⟨D,s,e⟩ := hit (insert y fin.toFinset)
      have fy : y ∈ insert y fin.toFinset := by simp
      have r := ((ret D).sides (s fy)).2 ((e _ fy).trans a)
      have := (ret D).high _ (s (Finset.mem_insert_of_mem
        (fin.mem_toFinset.mpr ⟨upper D,r⟩)))
      rw [M.L_self] at this
      unfold Red at this
      omega
    · exact (ww a).elim
  obtain ⟨u,lu,uy,b⟩ := below (ll.union lw).toFinset
  have out : u ∉ (ll.union lw).toFinset := by
    intro m
    have := b _ m
    rw [M.L_self] at this
    unfold Red at this
    omega
  rcases Q.forward.cover u with a | a | a
  · exact out ((ll.union lw).mem_toFinset.mpr (.inl ⟨lu,a⟩))
  · exact Q.forward.cut _ _ a qy uy
  · exact out ((ll.union lw).mem_toFinset.mpr (.inr ⟨lu,a⟩))

include thin in
/-- If only finitely many wall points have infinite degree, then
above each endpoint of an edge of finite-degree wall points there
must be a wall point of infinite degree. -/
theorem centreAbove {p y : X} (sp : SparseAt M P.W p) (sy : SparseAt M P.W y)
    (py : Red (M.L p y))
    (E : Finset X) (few : ∀ x, P.W x → x ∉ E → SparseAt M P.W x) :
    ∃ z, P.W z ∧ M.L y z = 3 ∧ Set.Infinite {t | P.W t ∧ Red (M.L z t)} := by
  classical
  have : Nonempty X := ⟨y⟩
  by_contra! above
  obtain ⟨w,z,ww,out,wz,wy,yz,r⟩ := P.wallPath thin sy (P.belowEdge sp py) E
  have := P.sparseTransitive thin (few w ww out) sy (above z wz yz) wy yz
  unfold Red at r
  omega

include thin in
theorem infiniteDegreeOfThin [Nonempty X] :
    ∃ x, P.W x ∧ Set.Infinite {y | P.W y ∧ Red (M.L x y)} := by
  by_contra! sparse
  obtain ⟨p,y,wp,wy,py⟩ :=
    separator M P.forward.cover P.forward.low P.forward.high P.forward.cut
  obtain ⟨z,wz,_,inf⟩ := P.centreAbove thin (sparse p wp) (sparse y wy) py ∅
    (fun x wx _ ↦ sparse x wx)
  exact inf (sparse z wz)

theorem infiniteDegree [Nonempty X] (none : ¬ Nested M) :
    ∃ x, P.W x ∧ Set.Infinite {y | P.W y ∧ Red (M.L x y)} :=
  P.infiniteDegreeOfThin fun ⟨T,t⟩ ↦ none ⟨_,T,P.colourRich (.inl rfl),t⟩

end Frame

variable (M)

/-- A single point belongs to infinitely many red triangles with a
common completion property on one side. -/
def InfiniteFan :=
  ∃ (x : X) (d : ℕ) (S : Set X), Red d ∧ S.Infinite ∧ (∀ y ∈ S, M.L x y = d) ∧
    ∀ J : Finset X, ↑J ⊆ S →
      Set.Infinite {z | Red (M.L x z) ∧ ∀ y ∈ J, Red (M.L y z)}

theorem infiniteFan [Nonempty X] : InfiniteFan M := by
  classical
  have find : ∃ (A : X → Prop) (x : X), Rich M A ∧ A x ∧
      Set.Infinite {y | A y ∧ Red (M.L x y)} := by
    by_cases nest : Nested M
    · obtain ⟨A,T,r,s,i,w⟩ := nest
      obtain ⟨x,tx⟩ := i.nonempty
      refine ⟨A,x,r,s x tx,fun fin ↦ ?_⟩
      obtain ⟨z,out,az,t⟩ := w (insert x fin.toFinset)
      exact out (Finset.mem_insert_of_mem (fin.mem_toFinset.mpr ⟨az,t x (by simp) tx⟩))
    obtain ⟨root⟩ := ‹Nonempty X›
    obtain ⟨P,_⟩ := avoidSign M root (.inl rfl)
    obtain ⟨x,wx,i⟩ := P.infiniteDegree nest
    exact ⟨P.W,x,P.richW,wx,i⟩
  obtain ⟨A,x,r,ax,i⟩ := find
  have sign : ∃ d, Red d ∧ Set.Infinite {y | A y ∧ M.L x y = d} := by
    by_contra! n
    apply i
    apply ((n 1 (.inl rfl)).union (n 2 (.inr rfl))).subset
    rintro y ⟨ay,e | e⟩
    · exact .inl ⟨ay,e⟩
    · exact .inr ⟨ay,e⟩
  obtain ⟨d,rd,inf⟩ := sign
  refine ⟨x,d,_,rd,inf,fun _ h ↦ h.2,fun J sub fin ↦ ?_⟩
  obtain ⟨z,out,t⟩ := r (insert x (J ∪ fin.toFinset))
  exact out (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (fin.mem_toFinset.mpr ⟨t x (by simp) ax,fun y hy ↦ t y (by simp [hy]) (sub hy).1⟩)))

/-- Two parts joined entirely in red in the neighbourhood of v on F,
with infinitely many other choices for the common neighbour. -/
def CompletedOn (F : Finset X) (v : X) (m n : ℕ) :=
  ∃ I J : Finset X, I ⊆ F ∧ J ⊆ F ∧ I.card = m ∧ J.card = n ∧
    (∀ x ∈ I, ∀ y ∈ J, Red (M.L x y)) ∧
    (∀ x ∈ I, Red (M.L x v)) ∧ (∀ y ∈ J, Red (M.L y v)) ∧
    Set.Infinite {z | (∀ x ∈ I, Red (M.L x z)) ∧ ∀ y ∈ J, Red (M.L y z)}

private theorem completeParts [DecidableEq X] {A : X → Prop} (rich : Rich M A)
    {I J F : Finset X} {v : X} (sub : I ∪ J ⊆ F)
    (inside : ∀ x ∈ I ∪ J, A x)
    (cross : ∀ x ∈ I, ∀ y ∈ J, Red (M.L x y))
    (hit : ∀ x ∈ I ∪ J, Red (M.L x v)) :
    CompletedOn M F v I.card J.card := by
  classical
  refine ⟨I,J,Finset.subset_union_left.trans sub,Finset.subset_union_right.trans sub,rfl,rfl,
    cross,fun x a ↦ hit x (by simp [a]),fun y b ↦ hit y (by simp [b]),fun fin ↦ ?_⟩
  obtain ⟨z,out,t⟩ := rich (I ∪ J ∪ fin.toFinset)
  exact out (Finset.mem_union_right _ (fin.mem_toFinset.mpr
    ⟨fun x a ↦ t x (by simp [a]) (inside x (by simp [a])),
     fun y b ↦ t y (by simp [b]) (inside y (by simp [b]))⟩))

/-- One finite test works for all returns. Either the middle completes
a star on n edges, or the low point completes an entire m by n grid
and the limiting lower side admits nesting. -/
theorem fanOrGridTest [Nonempty X] (m n : ℕ) :
    ∃ F : Finset X, ∀ l h w, Return M F l h w →
      CompletedOn M F w 1 n ∨ (Nested M ∧ CompletedOn M F l m n) := by
  classical
  by_contra! no
  choose l h w ret bad using no
  obtain ⟨P,hit⟩ := frameOfReturns M l h w ret
  by_cases nest : NestedIn M P.forward.L
  · obtain ⟨T,sub,inf,r⟩ := nest
    obtain ⟨I,inc,ci⟩ := inf.exists_subset_card_eq m
    have more : Set.Infinite {y | P.forward.L y ∧ ∀ x ∈ I, Red (M.L x y)} := by
      intro fin
      obtain ⟨z,out,az,t⟩ := r (I ∪ fin.toFinset)
      exact out (Finset.mem_union_right _ (fin.mem_toFinset.mpr
        ⟨az,fun x a ↦ t x (Finset.mem_union_left _ a) (inc a)⟩))
    obtain ⟨J,sj,cj⟩ := more.exists_subset_card_eq n
    obtain ⟨D,s,e⟩ := hit (I ∪ J)
    have inside (x) (a : x ∈ I ∪ J) : P.forward.L x :=
      (Finset.mem_union.mp a).elim (fun i ↦ sub x (inc i)) (fun j ↦ (sj j).1)
    have rich : Rich M P.forward.L := P.colourRich (.inl rfl)
    have c := completeParts M rich s inside (fun x i _ j ↦ (sj j).2 x i)
      (fun x a ↦ ((ret D).sides (s a)).1 ((e x a).trans (inside x a)))
    rw [ci,cj] at c
    exact (bad D).2 ⟨_,_,rich,sub,inf,r⟩ c
  obtain ⟨x,wx,inf⟩ := P.infiniteDegreeOfThin nest
  obtain ⟨J,sub,size⟩ := inf.exists_subset_card_eq n
  obtain ⟨D,s,e⟩ := hit ({x} ∪ J)
  have inside (y) (a : y ∈ ({x} : Finset X) ∪ J) : P.W y := by
    simp only [Finset.singleton_union,Finset.mem_insert] at a
    rcases a with rfl | m
    · exact wx
    · exact (sub m).1
  have c := completeParts M P.richW s inside
    (by intro u m y j; rw [Finset.mem_singleton.mp m]; exact (sub j).2)
    (fun y a ↦ by rw [e y a]; exact P.fw _ (inside y a))
  rw [size,Finset.card_singleton] at c
  exact (bad D).1 c

theorem fanTest [Nonempty X] (none : ¬ Nested M) (n : ℕ) :
    ∃ F : Finset X, ∀ l h w, Return M F l h w → CompletedOn M F w 1 n := by
  obtain ⟨F,test⟩ := fanOrGridTest M n n
  exact ⟨F,fun l h w r ↦ (test l h w r).resolve_right fun t ↦ none t.1⟩

theorem catalogInfiniteFan {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    InfiniteFan (sound.repOfNetwork sat) := by
  have : Nonempty X := ⟨root⟩
  exact infiniteFan _

end RACatalog.S0N2.RA79
