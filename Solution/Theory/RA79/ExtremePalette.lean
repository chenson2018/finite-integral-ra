/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Nesting
public import Solution.Theory.RA79.Cones

/-!
# The chromatic number at the two ends of a frame in 79₈₃

In the orientation of a frame the lower class can realize the middle
column. If every low region needs five colours, take successively
better realizations and interleave them with low points of the upper
class. These form a half-graph with prescribed blue directions.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

variable {X : Type*} {M : code.Rep X}

private theorem fourUnion {A B D : X → Prop} (a : Block M A) (b : Block M B)
    (cov : ∀ z, D z → A z ∨ B z) : ColoursOn M D 4 := by
  classical
  obtain ⟨u,h⟩ := splitBlock M a
  obtain ⟨v,t⟩ := splitBlock M b
  let f (x) : Fin 4 :=
    if A x then ⟨(u x).val,by omega⟩ else ⟨2+(v x).val,by omega⟩
  refine ⟨f,fun x y dx dy r e ↦ ?_⟩
  have eq := congrArg Fin.val e
  unfold f at eq
  split_ifs at eq with i j j <;> simp only at eq
  · exact h _ _ i j r (Fin.ext eq)
  · omega
  · omega
  exact t _ _ ((cov _ dx).resolve_left i) ((cov _ dy).resolve_left j) r (by omega)

namespace Frame

variable (P : Frame M)

/-- The first chain realizes the column on the test. Every point of the
second chain is low over the test and sees its lower members in red. -/
theorem halfOfLow
    (low : ∀ F : Finset X, ∃ y, P.H y ∧ Extreme M F (7-P.b) y) (E : Finset X) :
    ∃ x y a, HalfGraph M x y a P.b ∧
      (∀ i j, i < j → M.L (x i) (x j) = P.b ∧ M.L (y j) (y i) = P.b) ∧
      ∀ i, P.L (x i) ∧ P.H (y i) ∧ Extreme M E (7-P.b) (y i) ∧
        ∀ t ∈ E, M.L t (x i) = P.f t ∧ (P.L t → Red (M.L t (y i))) := by
  classical
  have b := P.blue
  have c : 7-P.b = 3 ∨ 7-P.b = 4 := by omega
  have hit {F : Finset X} {y z} (hy : P.H y) (e : Extreme M F (7-P.b) y)
      (m : z ∈ F) (lz : P.L z) : Red (M.L z y) := by
    exact (e z m).resolve_right fun t ↦ P.cut _ _ hy lz
      ((flip M c t).trans (by omega))
  let good (p : X × X) := P.L p.1 ∧ P.H p.2 ∧ Extreme M E (7-P.b) p.2 ∧
    ∀ t ∈ E, M.L t p.1 = P.f t ∧ (P.L t → Red (M.L t p.2))
  let rel (p q : X × X) := M.L p.1 q.1 = P.b ∧ M.L q.1 p.2 = P.b ∧
    Red (M.L p.1 q.2) ∧ (Red (M.L p.2 q.2) ∨ M.L p.2 q.2 = 7-P.b)
  have more (S : Finset (X × X)) (g : ∀ p ∈ S, good p) :
      ∃ q, good q ∧ ∀ p ∈ S, rel p q := by
    let D := E ∪ S.image Prod.fst ∪ S.image Prod.snd
    obtain ⟨x,l,e⟩ := P.frequent D
    obtain ⟨y,h,f⟩ := low D
    refine ⟨(x,y),⟨l,h,fun t m ↦ f t (by simp [D,m]),
      fun t m ↦ ⟨e t (by simp [D,m]),hit h f (by simp [D,m])⟩⟩,fun p m ↦ ?_⟩
    have u : p.1 ∈ D := by simp [D,Finset.mem_image_of_mem Prod.fst m]
    have v : p.2 ∈ D := by simp [D,Finset.mem_image_of_mem Prod.snd m]
    exact ⟨(e _ u).trans (P.fl _ (g p m).1),
      (flip M c ((e _ v).trans (P.fh _ (g p m).2.1))).trans (by omega),
      hit h f u (g p m).1,f _ v⟩
  obtain ⟨p,g,r⟩ := exists_seq_of_forall_finset_exists good rel more
  let col (x y : X) : Fin 5 := ⟨M.L x y,M.lt x y⟩
  obtain ⟨k,⟨a,d⟩,inc,s⟩ := thin fun i j ↦
    (col (p i).1 (p j).2,col (p i).2 (p j).2)
  have cross (i j) (lt : i < j) : M.L (p (k i)).1 (p (k j)).2 = a.val :=
    congrArg (fun t ↦ t.1.val) (s i j lt)
  have chain (i j) (lt : i < j) : M.L (p (k i)).2 (p (k j)).2 = d.val :=
    congrArg (fun t ↦ t.2.val) (s i j lt)
  obtain ⟨_,_,ra,rd⟩ := r _ _ (inc (show 0 < 1 by decide))
  rw [cross 0 1 (by decide)] at ra
  rw [chain 0 1 (by decide)] at rd
  have eq := rd.resolve_left fun red ↦
    comparable M red (chain 0 1 (by decide)) (chain 0 2 (by decide))
      (by rw [chain 1 2 (by decide)]; exact red)
  let x i := (p (k (2*i))).1
  let y i := (p (k (2*i+1))).2
  have xx (i j) (lt : i < j) : M.L (x i) (x j) = P.b :=
    (r _ _ (inc (show 2*i < 2*j by omega))).1
  have yy (i j) (lt : i < j) : M.L (y i) (y j) = 7-P.b :=
    (chain _ _ (by omega : 2*i+1 < 2*j+1)).trans eq
  refine ⟨x,y,a.val,⟨⟨_,b,xx⟩,⟨_,c,yy⟩,ra,b,fun i j le ↦
    cross _ _ (by omega : 2*i < 2*j+1),fun i j lt ↦
    (r _ _ (inc (show 2*j+1 < 2*i by omega))).2.1⟩,
    fun i j lt ↦ ⟨xx i j lt,(flip M c (yy i j lt)).trans (by omega)⟩,fun i ↦ ?_⟩
  exact ⟨(g _).1,(g _).2.1,(g _).2.2.1,fun t m ↦
    ⟨((g _).2.2.2 t m).1,((g _).2.2.2 t m).2⟩⟩

/-- The first chain realizes the column on the test. Every point of the
second chain is low over the test and sees its lower members in red. -/
theorem extremeHalf
    (five : ∀ F : Finset X, ¬ ColoursOn M (Extreme M F (7-P.b)) 4) (E : Finset X) :
    ∃ x y a, HalfGraph M x y a P.b ∧
      (∀ i j, i < j → M.L (x i) (x j) = P.b ∧ M.L (y j) (y i) = P.b) ∧
      ∀ i, P.L (x i) ∧ P.H (y i) ∧ Extreme M E (7-P.b) (y i) ∧
        ∀ t ∈ E, M.L t (x i) = P.f t ∧ (P.L t → Red (M.L t (y i))) := by
  have low (F : Finset X) : ∃ y, P.H y ∧ Extreme M F (7-P.b) y := by
    by_contra! bad
    exact five F (fourUnion P.low P.wall fun z h ↦
      (P.cover z).imp_right fun d ↦ d.resolve_left fun u ↦ bad _ u h)
  exact P.halfOfLow low E

/-- The two blocks witnessing the four-colour bound can be fixed
before the choice of the finite test. -/
theorem twoBlocksAtEnd (none : ∀ x y a b, ¬ HalfGraph M x y a b) :
    ∃ F : Finset X, ∀ y, Extreme M F (7-P.b) y → P.L y ∨ P.W y := by
  by_contra! bad
  have low (F : Finset X) : ∃ y, P.H y ∧ Extreme M F (7-P.b) y := by
    obtain ⟨y,e,l,w⟩ := bad F
    exact ⟨y,((P.cover y).resolve_left l).resolve_right w,e⟩
  obtain ⟨x,y,a,h,_⟩ := P.halfOfLow low ∅
  exact none _ _ _ _ h

/-- When both ends require five colours, the descending chain has a
common red neighbourhood containing every sufficiently high lower point.
These common contacts are themselves arbitrarily high. -/
theorem extremeBiclique [Nonempty X]
    (five : ∀ b, b = 3 ∨ b = 4 → ∀ F : Finset X, ¬ ColoursOn M (Extreme M F b) 4)
    (E : Finset X) :
    ∃ x y a, HalfGraph M x y a P.b ∧
      (∀ i j, i < j → M.L (x i) (x j) = P.b ∧ M.L (y j) (y i) = P.b) ∧
      (∀ i, P.L (x i) ∧ P.H (y i) ∧ Extreme M E (7-P.b) (y i) ∧
        ∀ t ∈ E, M.L t (x i) = P.f t ∧ (P.L t → Red (M.L t (y i)))) ∧
      ∀ F : Finset X, ∃ z, P.L z ∧ Extreme M F P.b z ∧ ∀ i, Red (M.L z (y i)) := by
  classical
  obtain ⟨G,order⟩ := extremeOrder M
  have b := P.blue
  obtain ⟨x,y,a,h,r,g⟩ := P.extremeHalf (five _ (by omega)) (E ∪ G)
  refine ⟨x,y,a,h,r,fun i ↦ ⟨(g i).1,(g i).2.1,
    fun _ m ↦ (g i).2.2.1 _ (Finset.mem_union_left _ m),
    fun _ m ↦ (g i).2.2.2 _ (Finset.mem_union_left _ m)⟩,fun F ↦ ?_⟩
  obtain ⟨z,l,t⟩ : ∃ z, P.L z ∧ Extreme M (F ∪ G) P.b z := by
    by_contra! n
    exact five _ b _ (fourUnion P.high P.wall fun u e ↦
      (P.cover u).resolve_left fun m ↦ n u m e)
  refine ⟨z,l,fun _ m ↦ t _ (Finset.mem_union_left _ m),fun i ↦ ?_⟩
  have u : Extreme M G (7-P.b) (y i) :=
    fun _ m ↦ (g i).2.2.1 _ (Finset.mem_union_right _ m)
  have v : Extreme M G P.b z := fun _ m ↦ t _ (Finset.mem_union_right _ m)
  have no := P.cut _ _ (g i).2.1 l
  rcases b with e|e <;> rw [e] at u v no
  · exact reverseRed M ((order _ _ u v).resolve_right no)
  exact (order _ _ v u).resolve_right fun p ↦ no (flip M (.inl rfl) p)

/-- Four colours suffice on a low region in the orientation of
the frame unless a half-graph is present. -/
theorem fourAtEnd (none : ∀ x y a b, ¬ HalfGraph M x y a b) :
    ∃ F : Finset X, ColoursOn M (Extreme M F (7-P.b)) 4 := by
  obtain ⟨F,c⟩ := P.twoBlocksAtEnd none
  exact ⟨F,fourUnion P.low P.wall c⟩

end Frame

/-- Without half-graphs at least one of the two directions admits
a four-colourable extreme region. -/
theorem fourAtSomeEnd [Nonempty X] (none : ∀ x y a b, ¬ HalfGraph M x y a b) :
    ∃ b, (b = 3 ∨ b = 4) ∧ ∃ F : Finset X, ColoursOn M (Extreme M F b) 4 := by
  obtain ⟨root⟩ := ‹Nonempty X›
  choose l h w ret _ using returns M root (.inl rfl) (.inl rfl)
  obtain ⟨P,_⟩ := frameOfReturns M l h w ret
  exact ⟨_,by have := P.blue; omega,P.fourAtEnd none⟩

end RACatalog.S0N2.RA79
