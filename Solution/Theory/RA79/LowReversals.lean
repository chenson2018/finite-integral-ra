/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SignedLow

/-! # Isolated changes of sign at a single low limit -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {A Q : Vertex M} {d : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e) (fin : StraightEnds M)

/-- All sufficiently accurate representatives of every low neighbour of
A have an edge of sign d inside A. -/
structure Locked (A : Vertex M) (d : ℕ) : Prop where
  red : Red d
  force : ∀ Q : Vertex M, Q.EndAt 4 → Q.Adj A →
    Forces M Q.val (fun x ↦ A.val x ∧ ∃ t, A.val t ∧ M.L x t = d)

include free fin in
theorem Locked.excludes (h : Locked A d) {P : X → ℕ} (s : SignedLow M P) :
    Forces M A.val (fun a ↦ P a ≠ d) := by
  classical
  have n : ¬ From M A.val (fun a ↦ P a = d) := by
    intro f
    obtain ⟨Q,q,t,k⟩ := s.avoid free fin A h.red f
    exact k (h.force Q q t)
  obtain ⟨F,fail⟩ := not_forall.mp n
  exact ⟨F,fun a o t e ↦ fail ⟨a,o,e,t⟩⟩

def Over (Q : Vertex M) (P : X → ℕ) := SignedLow M P ∧ ∀ t, Q.val t ↔ Red (P t)

include fin in
private theorem oneSupport (A : Vertex M) (r : Red d) :
    ∃ Q : Vertex M, Q.EndAt 4 ∧ From M A.val (fun a ↦ ∃ P, Over Q P ∧ P a = d) := by
  classical
  let L := {Q : Vertex M | Q.EndAt 4}
  let := (fin.finite 4 (.inr rfl)).fintype
  by_contra! fail
  choose E bad using fun q : ↥L ↦ not_forall.mp (fail q.val q.property)
  obtain ⟨a,o,t⟩ := A.property (Finset.univ.biUnion E)
  obtain ⟨P,s,e⟩ := signedHit M a r
  let q : ↥L := ⟨⟨_,s.endAt.limit⟩,s.endAt⟩
  have sub : E q ⊆ Finset.univ.biUnion E := fun _ m ↦
    Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,m⟩
  exact bad q ⟨a,fun m ↦ o (sub m),⟨P,⟨s,fun _ ↦ Iff.rfl⟩,e⟩,fun u m ↦ t u (sub m)⟩

/-- The limiting profile is again realizable at the low end. -/
private theorem clusterOver (f : From M A.val (fun a ↦ ∃ P, Over Q P ∧ P a = d)) :
    ∃ R, Over Q R ∧ ∀ F : Finset X, ∃ a ∉ F, ∃ P, Over Q P ∧ P a = d ∧
      ∀ t ∈ F, (A.val t ↔ Red (M.L t a)) ∧ P t = R t := by
  classical
  choose a o hit test using f
  choose P h e using hit
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  have bound (F t) : P F t ≤ 2 := by
    obtain ⟨_,_,g⟩ := (h F).1 {t}
    exact (g _ (by simp)).2.2
  let c (t : X) (F : Finset X) : Fin 3 := ⟨P F t,Nat.lt_succ_of_le (bound F t)⟩
  have pick t : ∃ i : Fin 3, ∀ᶠ F in (U : Filter _), c t F = i :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun F ↦ ⟨c t F,rfl⟩)
  choose r eq using pick
  let R t := (r t).val
  have close (F : Finset X) : ∃ G, F ⊆ G ∧ ∀ t ∈ F, P G t = R t := by
    have large : ∀ᶠ G in (U : Filter _), F ⊆ G :=
      (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
    exact (large.and ((eventually_all_finset F).mpr fun t _ ↦
      (eq t).mono fun _ l ↦ congrArg Fin.val l)).exists
  refine ⟨R,⟨fun F ↦ ?_,fun t ↦ ?_⟩,fun F ↦ ?_⟩
  · obtain ⟨G,_,z⟩ := close F
    obtain ⟨x,u,t⟩ := (h G).1 F
    exact ⟨x,u,fun y m ↦ by rw [← z y m]; exact t y m⟩
  · obtain ⟨G,_,z⟩ := close {t}
    rw [← z t (by simp)]
    exact (h G).2 t
  obtain ⟨G,u,z⟩ := close F
  exact ⟨a G,fun m ↦ o G (u m),P G,h G,e G,fun t m ↦ ⟨test G t (u m),z t m⟩⟩

/-- Where two signs differ there is no internal red edge at all. -/
theorem Over.isolated {P R : X → ℕ} (p : Over Q P) (r : Over Q R)
    {a : X} (qa : Q.val a) (diff : P a ≠ R a) (t : X) (qt : Q.val t) :
    ¬ Red (M.L a t) := by
  classical
  intro at'
  have value {S : X → ℕ} (s : Over Q S) : S a = M.L a t := by
    obtain ⟨x,_,g⟩ := s.1 {a,t}
    have ax := (matchRed (g a (by simp)).1).mp ((s.2 a).mp qa)
    have tx := (matchRed (g t (by simp)).1).mp ((s.2 t).mp qt)
    have e := (cyc at' rfl ax tx).1
    exact ((g a (by simp)).1 _ at').mpr ((rev (rr at') e).trans (rd at'))
  exact diff ((value p).trans (value r).symm)

/-- A sequence of exceptional signs at one support. Each row is available
arbitrarily low on any finite set of columns. -/
structure Reversals (A Q : Vertex M) (d : ℕ) (R : X → ℕ) : Prop where
  lock : Locked A d
  low : Q.EndAt 4
  adjacent : Q.Adj A
  base : Over Q R
  nearby : ∀ F : Finset X, ∃ a ∉ F, ∃ P, Over Q P ∧ P a = d ∧ R a = 3 - d ∧
    ∀ t ∈ F, (A.val t ↔ Red (M.L t a)) ∧ P t = R t

include free fin in
theorem Locked.reversals (h : Locked A d) : ∃ Q R, Reversals A Q d R := by
  classical
  obtain ⟨Q,q,f⟩ := oneSupport fin A h.red
  have aq : A.Adj Q := by
    intro F
    obtain ⟨a,o,⟨P,s,e⟩,t⟩ := f F
    exact ⟨a,o,(s.2 a).mpr (e.symm ▸ h.red),t⟩
  obtain ⟨R,r,g⟩ := clusterOver (A := A) f
  obtain ⟨E,t⟩ := h.excludes free fin r.1
  refine ⟨Q,R,h,q,aq.symm free,r,fun F ↦ ?_⟩
  obtain ⟨a,o,P,s,e,u⟩ := g (E ∪ F)
  have ne := t a (fun m ↦ o (by simp [m])) (fun y m ↦ (u y (by simp [m])).1)
  have red := (r.2 a).mp ((s.2 a).mpr (e.symm ▸ h.red))
  have rd' := h.red
  exact ⟨a,fun m ↦ o (by simp [m]),P,s,e,by unfold Red at red rd'; omega,
    fun y m ↦ u y (by simp [m])⟩

variable {R : X → ℕ}

theorem Reversals.disjoint (p : Reversals A Q d R) (t : X) (a : A.val t) : ¬ Q.val t := by
  classical
  obtain ⟨x,_,P,s,e,l,g⟩ := p.nearby {t}
  have r := p.lock.red
  have ne : P x ≠ R x := by unfold Red at r; omega
  exact fun qt ↦ s.isolated p.base ((s.2 x).mpr (e.symm ▸ r)) ne t qt
    (reverseRed M ((g t (by simp)).1.mp a))

include free fin in
theorem Reversals.array (p : Reversals A Q d R) (E : Finset X) :
    ∃ (a : ℕ → X) (P : ℕ → X → ℕ), BlueChain M a ∧
      (∀ i, Over Q (P i) ∧ P i (a i) = d ∧ R (a i) = 3 - d ∧ a i ∉ E ∧
        ∀ t ∈ E, (A.val t ↔ Red (M.L t (a i))) ∧ P i t = R t) ∧
      ∀ i j, i ≠ j → P i (a j) = 3 - d := by
  classical
  let good (z : X × (X → ℕ)) := Over Q z.2 ∧ z.2 z.1 = d ∧ R z.1 = 3 - d ∧ z.1 ∉ E ∧
    ∀ t ∈ E, (A.val t ↔ Red (M.L t z.1)) ∧ z.2 t = R t
  let rel (z w : X × (X → ℕ)) := z.2 w.1 = 3 - d ∧ w.2 z.1 = 3 - d
  have red := p.lock.red
  have more (S : Finset (X × (X → ℕ))) (h : ∀ z ∈ S, good z) :
      ∃ w, good w ∧ ∀ z ∈ S, rel z w := by
    choose F avoid using fun i : ↥S ↦ p.lock.excludes free fin (h _ i.property).1.1
    obtain ⟨a,o,P,s,e,l,g⟩ := p.nearby (E ∪ S.image Prod.fst ∪ Finset.univ.biUnion F)
    refine ⟨(a,P),⟨s,e,l,fun m ↦ o (by simp [m]),fun t m ↦ g t (by simp [m])⟩,fun z m ↦ ?_⟩
    let i : ↥S := ⟨z,m⟩
    have sub : F i ⊆ Finset.univ.biUnion F := fun _ n ↦
      Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,n⟩
    have n : z.2 a ≠ d := avoid i _ (fun u ↦ o (Finset.mem_union_right _ (sub u)))
      (fun t u ↦ (g t (Finset.mem_union_right _ (sub u))).1)
    have r := ((h z m).1.2 a).mp ((s.2 a).mpr (e.symm ▸ red))
    have mem := Finset.mem_image_of_mem (@Prod.fst X (X → ℕ)) m
    exact ⟨by change z.2 a = _; unfold Red at r red; omega,
      (g _ (Finset.mem_union_left _ (Finset.mem_union_right _ mem))).2.trans
        (h z m).2.2.1⟩
  obtain ⟨z,h,t⟩ := exists_seq_of_forall_finset_exists good rel more
  obtain ⟨k,b,inc,eq⟩ := thin fun i j ↦ (⟨M.L (z i).1 (z j).1,M.lt _ _⟩ : Fin 5)
  let a i := (z (k i)).1
  have lab (i j) (u : i < j) : M.L (a i) (a j) = b.val := congrArg Fin.val (eq i j u)
  have nz : b.val ≠ 0 := by
    intro n
    have same := (M.eq_zero_iff _ _).mp ((lab 0 1 (by decide)).trans n)
    have s : (z (k 0)).2 (a 1) = 3 - d := (t _ _ (inc (by decide : 0 < 1))).1
    rw [← same] at s
    have e : (z (k 0)).2 (a 0) = d := (h _).2.1
    unfold Red at red
    omega
  have nr : ¬ Red b.val := fun r ↦ comparable M r (lab 0 1 (by decide))
    (lab 0 2 (by decide)) (by rw [lab 1 2 (by decide)]; exact r)
  refine ⟨a,fun i ↦ (z (k i)).2,⟨_,by unfold Red at nr; omega,lab⟩,
    fun i ↦ h _,fun i j n ↦ ?_⟩
  rcases n.lt_or_gt with l|l
  · exact (t _ _ (inc l)).1
  exact (t _ _ (inc l)).2

end RACatalog.S0N2.RA79.PageCover.Vertex
