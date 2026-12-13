/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ExtremeInternal
public import Solution.Theory.RA79.MiddleAccumulation

/-! # Triangles from a single choice of return centre -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {A B C H K : Vertex M} {b : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

private theorem same {x y z : X} (a : A.val x) (u : A.val y) (v : A.val z)
    (r : Red (M.L x y)) (s : Red (M.L x z)) : M.L x y = M.L x z := by
  obtain ⟨d,k,n⟩ := A.property.allFrom.block x a
  have := n y u
  have := n z v
  unfold Red at r s k
  omega

private theorem Mid.split (m : Mid A B C b) {x : X}
    (bx : B.val x) (cx : C.val x) (ext : External M A.val x) :
    ∃ p, ¬ A.val p ∧ B.val p ∧ Red (M.L x p) ∧
      ∀ h, M.L x h = M.L x p → ¬ C.val h := by
  obtain ⟨p,np,e⟩ := ext 1 (.inl rfl)
  obtain ⟨q,nq,f⟩ := ext 2 (.inr rfl)
  have r : Red (M.L x p) := .inl e
  have s : Red (M.L x q) := .inr f
  rcases (m.centre.cover q).resolve_left nq with u|u
  · have v := ((m.centre.cover p).resolve_left np).resolve_left
      (fun h ↦ by have := same bx h u r s; omega)
    refine ⟨q,nq,u,s,fun t g k ↦ ?_⟩
    have := same cx k v (g.symm ▸ s) r
    omega
  have v := ((m.centre.cover p).resolve_left np).resolve_right
    (fun h ↦ by have := same cx h u r s; omega)
  refine ⟨p,np,v,r,fun t g k ↦ ?_⟩
  have := same cx k u (g.symm ▸ r) s
  omega

include free in
/-- Fixing the centre and leaf fixes the blue direction, even when
the middle varies. Neither end needs to be finite. -/
theorem Mid.noFlip (m : Mid A B C b) (blue : Blue b) (n : Mid A B H (7 - b)) : False := by
  classical
  obtain ⟨G⟩ := diagram free A
  obtain ⟨f,h,t,_⟩ := G.sample {A,B,C,H}
  have a := h A (by simp)
  have bx := (a B (by simp)).mpr m.left
  have ext := t A (by simp) A (by simp)
  obtain ⟨p,np,bp,r,avoid⟩ := m.split bx ((a C (by simp)).mpr m.right) ext
  obtain ⟨q,_,bq,s,skip⟩ := n.split bx ((a H (by simp)).mpr n.right) ext
  have eq := same bx bp bq r s
  obtain ⟨z,nz,e⟩ := t A (by simp) B (by simp) _ r
  have u := m.order z p nz (avoid _ e) np (avoid _ rfl)
  have v := n.order z p nz (skip _ (e.trans eq)) np (skip _ eq)
  have ne : p ≠ z := fun l ↦ nz (l ▸ bp)
  have neq := mt (M.eq_zero_iff p z).mp ne
  have nr := comparable M r rfl e
  have lt : M.L p z < 5 := M.lt _ _
  unfold Red at nr
  rcases blue with rfl|rfl <;> omega

include free in
/-- Even if the end of the leaf is infinite, each suitable point x
in the two leaves belongs to an end limit adjacent to B. -/
theorem Mid.leafAtPoint (m : Mid A B C b) (blue : Blue b) {x : X}
    (bx : B.val x) (cx : C.val x) (ext : External M A.val x) :
    ∃ D : Vertex M, D.EndAt b ∧ D.val x ∧ B.Adj D := by
  classical
  obtain ⟨p,np,_,r,avoid⟩ := m.split bx cx ext
  obtain ⟨D,d,u,k⟩ := signedExtreme (M := M) blue x (rr r)
  refine ⟨D,d,u,Adj.symm free ?_⟩
  intro F
  obtain ⟨y,o,e,g⟩ := k (insert p F)
  have eq := (rev (rr r) e).trans (rd r)
  refine ⟨y,fun l ↦ o (Finset.mem_insert_of_mem l),?_,fun z l ↦
    (g z (Finset.mem_insert_of_mem l)).1⟩
  by_contra n
  exact m.order y p n (avoid _ eq) np (avoid _ rfl)
    ((g p (by simp)).2.resolve_left (comparable M r rfl eq))

include free in
/-- If no triangle exists, take a fresh pair of extreme points.
The high point is exclusive to the leaf. The return order then
puts the middle in at least one of the two leaves. -/
private theorem Mid.openSample (m : Mid A B C b) (blue : Blue b) (a : A.EndAt (7 - b))
    (no : ∀ D : Vertex M, D.EndAt b → B.Adj D → ¬ A.Adj D) (F : Finset X) :
    ∃ x ∉ F, ∃ h ∉ F, ∃ w ∉ F, M.L h w = b ∧ M.L w x = b ∧
      (B.val w ∨ C.val w) ∧ ¬ A.val h ∧
      (∀ t ∈ F, (A.val t ↔ Red (M.L t x)) ∧ (Red (M.L t x) ∨ M.L t x = 7-b)) ∧
      ∀ t ∈ F, Red (M.L t h) ∨ M.L t h = b := by
  classical
  obtain ⟨E,e⟩ := observe free (Set.toFinite ({B,C} : Set (Vertex M))) A
  have s := A.property.finiteExceptions
  obtain ⟨x,o,t⟩ := a (F ∪ E ∪ s.toFinset)
  have obs := e x (fun z ↦ o (by simp [z])) (fun y z ↦ (t y (by simp [z])).1)
  have ext : External M A.val x := by
    by_contra bad
    exact o (Finset.mem_union_right _ (s.mem_toFinset.mpr bad))
  obtain ⟨p,np,_,r,avoid⟩ := m.split ((obs B (by simp)).mpr m.left)
    ((obs C (by simp)).mpr m.right) ext
  obtain ⟨D,d,_,k⟩ := signedExtreme (M := M) blue x (rr r)
  have good (G : Finset X) :
      ∃ h ∉ G, B.val h ∧ ¬ C.val h ∧ Red (M.L h x) ∧
        ∀ y ∈ G, (D.val y ↔ Red (M.L y h)) ∧ (Red (M.L y h) ∨ M.L y h = b) := by
    obtain ⟨h,u,v,g⟩ := k (insert p G)
    have eq := (rev (rr r) v).trans (rd r)
    refine ⟨h,fun z ↦ u (by simp [z]),?_,avoid _ eq,v.symm ▸ rr r,fun y z ↦ g y (by simp [z])⟩
    by_contra n
    exact m.order h p n (avoid _ eq) np (avoid _ rfl)
      ((g p (by simp)).2.resolve_left (comparable M r rfl eq))
  have db : D.Adj B := by
    intro G
    obtain ⟨h,u,v,_,_,g⟩ := good G
    exact ⟨h,u,v,fun y z ↦ (g y z).1⟩
  obtain ⟨G,g⟩ := D.property.contactTest free A.property
  obtain ⟨h,u,_,ch,hx,v⟩ := good (F ∪ G)
  have ah : ¬ A.val h := fun z ↦ no D d (db.symm free)
    ((contact free D.property A.property).mp
      ((g h (fun l ↦ u (by simp [l])) (fun y l ↦ (v y (by simp [l])).1)).mp z))
  obtain ⟨w,hw,wx⟩ := middle M blue hx
  refine ⟨x,fun z ↦ o (by simp [z]),h,fun z ↦ u (by simp [z]),w,?_,hw,wx,?_,ah,
    fun y z ↦ t y (by simp [z]),fun y z ↦ (v y (by simp [z])).2⟩
  · intro z
    have := (t w (by simp [z])).2
    unfold Red at this
    unfold Blue at blue
    omega
  exact or_iff_not_imp_left.mpr fun n ↦ by_contra fun q ↦ m.order w h n q ah ch hw

include free in
/-- At either end, every mixed edge centred on the other end
lies in a triangle with a second vertex at the prescribed end. -/
theorem Mid.openTriangle (m : Mid A B C b) (blue : Blue b) (a : A.EndAt (7 - b)) :
    ∃ D : Vertex M, D.EndAt b ∧ A.Adj D ∧ B.Adj D := by
  classical
  by_contra fail
  have no (D : Vertex M) (d : D.EndAt b) (bd : B.Adj D) : ¬ A.Adj D :=
    fun ad ↦ fail ⟨D,d,ad,bd⟩
  choose x xo h ho w wo hw wx side out low high using m.openSample free blue a no
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨H,_,v⟩ := cluster (fun F y ↦ Red (M.L y (h F))) U
  obtain ⟨D,_,z⟩ := cluster (fun F y ↦ Red (M.L y (w F))) U
  have test (F : Finset X) : ∃ G : Finset X, F ⊆ G ∧
      (∀ y ∈ F, H y ↔ Red (M.L y (h G))) ∧ (∀ y ∈ F, D y ↔ Red (M.L y (w G))) :=
    (((eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)).and ((v F).and (z F))).exists
  have limH : Limit M H := by
    intro F
    obtain ⟨G,s,t,_⟩ := test F
    exact ⟨_,fun l ↦ ho G (s l),t⟩
  have limD : Limit M D := by
    intro F
    obtain ⟨G,s,_,t⟩ := test F
    exact ⟨_,fun l ↦ wo G (s l),t⟩
  have ha : ¬ From M H A.val := by
    obtain ⟨F,f⟩ := limH.contactTest free A.property
    obtain ⟨G,s,t,_⟩ := test F
    exact mt (f _ (fun l ↦ ho G (s l)) t).mpr (out G)
  have cover (y : X) : A.val y ∨ H y ∨ D y := by
    obtain ⟨G,s,t,u⟩ := test {y}
    have l := Finset.mem_singleton_self y
    obtain ⟨ax,p⟩ := low G y (s l)
    rw [ax,t y l,u y l]
    by_contra! bad
    exact tri blue ((flip M (br blue) (p.resolve_left bad.1)).trans (bd blue))
      (step M blue ((high G y (s l)).resolve_left bad.2.1) (hw G) bad.2.2) (wx G)
  have ad : From M A.val D := by
    obtain ⟨E,e⟩ := A.property.contactTest free A.property
    obtain ⟨T,t⟩ := A.property.contactTest free limH
    intro F
    obtain ⟨y,o,p⟩ := A.property (F ∪ E ∪ T)
    have obs := e y (fun l ↦ o (by simp [l])) (fun u l ↦ p u (by simp [l]))
    have obs' := t y (fun l ↦ o (by simp [l])) (fun u l ↦ p u (by simp [l]))
    exact ⟨y,fun l ↦ o (by simp [l]),((cover y).resolve_left (mt obs.mp (irreflexive free A)))
      |>.resolve_left (mt obs'.mp (mt (contact free A.property limH).mp ha)),
      fun u l ↦ p u (by simp [l])⟩
  have holes : Holes M A.val D := by
    intro F
    obtain ⟨G,s,_,t⟩ := test F
    exact ⟨_,fun l ↦ xo G (s l),_,fun l ↦ wo G (s l),fun r ↦ rb (reverseRed M r) blue (wx G),
      fun y l ↦ (low G y (s l)).1,t⟩
  have da := (contact free A.property limD).mp ad
  have db := holes.excludeOfFree free A.property limD da m.left B.property m.right C.property
    m.centre.cover
  have dc := holes.excludeOfFree free A.property limD da m.right C.property m.left B.property
    (fun y ↦ by have := m.centre.cover y; tauto)
  obtain ⟨E,e⟩ := limD.contactTest free B.property
  obtain ⟨F,f⟩ := limD.contactTest free C.property
  obtain ⟨G,s,_,t⟩ := test (E ∪ F)
  rcases side G with u|u
  · exact db ((e _ (fun l ↦ wo G (s (by simp [l]))) (fun y l ↦ t y (by simp [l]))).mp u)
  exact dc ((f _ (fun l ↦ wo G (s (by simp [l]))) (fun y l ↦ t y (by simp [l]))).mp u)

include free in
/-- Only the end of the leaf has to be finite. -/
theorem Mid.triangleAtLeaf (m : Mid A B C b) (blue : Blue b)
    (small : Set.Finite {I : Vertex M | I.EndAt b}) :
    ∃ D : Vertex M, D.EndAt b ∧ A.Adj D ∧ B.Adj D := by
  classical
  obtain ⟨G⟩ := diagram free A
  let S := insert A (insert B (insert C small.toFinset))
  obtain ⟨f,h,t,_⟩ := G.sample S
  have a : A ∈ S := by simp [S]
  have bx := (h A a B (by simp [S])).mpr m.left
  have cx := (h A a C (by simp [S])).mpr m.right
  obtain ⟨D,d,u,bd⟩ := m.leafAtPoint free blue bx cx (t A a A a)
  exact ⟨D,d,(h A a D (by simp [S,d])).mp u,bd⟩

include free in
theorem oneMid (blue : Blue b) (a : A.EndAt (7 - b)) (l : B.EndAt b)
    (ab : A.Adj B) : (∃ C, Mid A B C b) ∨ (∃ C, Mid B A C (7 - b)) := by
  have get {U V : Vertex M} (u : U.EndAt 4) (v : V.EndAt 3) (uv : U.Adj V) :
      (∃ W, Mid U V W 3) ∨ (∃ W, Mid V U W 4) := by
    rcases lowCentreOrAccumulation free u v uv with ⟨P,_,n,o,h,c⟩|⟨P,⟨_,n,o,h,c⟩,_⟩
    · change Centre M U.val V.val P at c
      exact .inl ⟨⟨P,c.right.limit⟩,c,h,n,o⟩
    change Centre M V.val U.val P at c
    exact .inr ⟨⟨P,c.right.limit⟩,c,h,fun t i j ↦ n t j i,
      fun x y p q r s e ↦ o y x r s p q (flip M (.inr rfl) e)⟩
  rcases blue with rfl|rfl
  · exact get a l ab
  exact (get l a (ab.symm free)).symm

include free in
/-- If both endpoints occur at both ends, each can be the centre.
Their two returns have the same blue direction, so each assignment
of the endpoints to the ends has only one possible centre. -/
theorem sharedEnds {A B : Vertex M}
    (a : A.EndAt 4) (a' : A.EndAt 3) (l : B.EndAt 4) (l' : B.EndAt 3)
    (ab : A.Adj B) :
    ∃ b C D, Blue b ∧ Mid A B C b ∧ Mid B A D b ∧
      (∀ T, ¬ Mid A B T (7 - b)) ∧ (∀ T, ¬ Mid B A T (7 - b)) := by
  have both {b : ℕ} {C D : Vertex M} (blue : Blue b) (m : Mid A B C b) (n : Mid B A D b) :=
    And.intro (fun T ↦ m.noFlip free blue (H := T)) (fun T ↦ n.noFlip free blue (H := T))
  have p := oneMid free (show Blue 3 from .inl rfl) a l' ab
  have q := oneMid free (show Blue 4 from .inr rfl) a' l ab
  rcases p with ⟨C,m⟩|⟨D,n⟩ <;> rcases q with ⟨T,t⟩|⟨U,u⟩
  · exact (m.noFlip free (.inl rfl) t).elim
  · exact ⟨3,C,U,.inl rfl,m,u,both (.inl rfl) m u⟩
  · exact ⟨4,T,D,.inr rfl,t,n,both (.inr rfl) t n⟩
  · exact (n.noFlip free (.inr rfl) u).elim

variable (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})

include free in
theorem mixedTriangle (blue : Blue b) (a : A.EndAt (7 - b)) (l : B.EndAt b)
    (ab : A.Adj B) : ∃ D, A.Adj D ∧ B.Adj D ∧ (D.EndAt b ∨ D.EndAt (7 - b)) := by
  rcases oneMid free blue a l ab with ⟨_,m⟩|⟨_,m⟩
  · obtain ⟨D,d,u,v⟩ := m.openTriangle free blue a
    exact ⟨D,u,v,.inl d⟩
  obtain ⟨D,d,u,v⟩ := m.openTriangle free (br blue) (by rwa [bd blue] : B.EndAt (7 - (7 - b)))
  exact ⟨D,v,u,.inr d⟩

include free in
/-- A single centred edge fixes its direction relative to all other
opposite neighbours, even those admitting only the other centre. -/
theorem Diagram.singleCentre (G : Diagram M) (m : Mid A B C b) (blue : Blue b)
    (a : A.EndAt (7 - b)) (h : H.EndAt b) (ah : A.Adj H) (bh : ¬ B.Adj H) :
    G.arrow A B ↔ G.arrow A H := by
  classical
  obtain ⟨D,_,ad,bd⟩ := m.openTriangle free blue a
  obtain ⟨K,ak,hk,_⟩ := mixedTriangle free blue a h ah
  obtain ⟨f,c,t,w⟩ := G.sample {A,B,C,H,D,K}
  have obs := c A (by simp)
  have bx := (obs B (by simp)).mpr m.left
  have cx := (obs C (by simp)).mpr m.right
  have hx := (obs H (by simp)).mpr ah
  obtain ⟨p,np,bp,r,avoid⟩ := m.split bx cx (t A (by simp) A (by simp))
  have eq : M.L (f A) p = G.label A D := by
    rw [← w A (by simp) D (by simp)]
    exact same bx bp ((c D (by simp) B (by simp)).mpr (bd.symm free)) r
      ((w A (by simp) D (by simp)).symm ▸ (G.red _ _).mp ad)
  have s := G.cycSign m.left ad bd
  by_cases ch : H.Adj C
  · have g := (G.red _ _).mp ah
    rw [← w A (by simp) H (by simp)] at g
    have n : G.label A H ≠ G.label A D := by
      rw [← eq,← w A (by simp) H (by simp)]
      exact fun e ↦ avoid _ e ((c H (by simp) C (by simp)).mpr ch)
    rw [w A (by simp) H (by simp)] at g
    unfold arrow at *
    unfold Red at r g
    omega
  have hp : H.val p := by
    obtain ⟨F,g⟩ := observe free (Set.toFinite ({B,C} : Set (Vertex M))) H
    obtain ⟨y,o,k⟩ := h (insert p F)
    have u := g y (fun z ↦ o (Finset.mem_insert_of_mem z))
      (fun z e ↦ (k z (Finset.mem_insert_of_mem e)).1)
    obtain ⟨e,d⟩ := k p (by simp)
    exact e.mpr (d.resolve_right (m.order y p (mt (u B (by simp)).mp
      (fun z ↦ bh (z.symm free))) (mt (u C (by simp)).mp ch) np (avoid _ rfl)))
  have eq' : M.L (f A) p = G.label A K := by
    rw [← w A (by simp) K (by simp)]
    exact same hx hp ((c K (by simp) H (by simp)).mpr (hk.symm free)) r
      ((w A (by simp) K (by simp)).symm ▸ (G.red _ _).mp ak)
  have z := G.cycSign ah ak hk
  unfold arrow at *
  omega

namespace Diagram
variable (G : Diagram M)

include free in
/-- A triangle through each contact suffices to recover both signs in
the diagram, even if A itself belongs to neither end. -/
theorem signsOfTriangles (blue : Blue b) (sm : Set.Finite {I : Vertex M | I.EndAt b})
    (triangles : ∀ B : Vertex M, B.EndAt b → A.Adj B →
      ∃ D, A.Adj D ∧ B.Adj D ∧ (D.EndAt b ∨ D.EndAt (7 - b)))
    {d : ℕ} (r : Red d) : ∃ B : Vertex M, B.EndAt b ∧ A.Adj B ∧ G.label A B = d := by
  classical
  let L := {B : Vertex M | B.EndAt b ∧ A.Adj B}
  have lfin : L.Finite := sm.subset fun _ h ↦ h.1
  let := lfin.fintype
  choose D t using fun B : ↥L ↦ triangles B.val B.property.1 B.property.2
  have fin := (sm.union (Set.finite_range D)).insert A
  obtain ⟨f,c,_,w⟩ := G.sample fin.toFinset
  have am : A ∈ fin.toFinset := fin.mem_toFinset.mpr (.inl rfl)
  obtain ⟨B,l,u,g⟩ := signedEnd (M := M) blue (f A) (rr r)
  have bm : B ∈ fin.toFinset := fin.mem_toFinset.mpr (.inr (.inl l))
  have ab := (c A am B bm).mp u
  let i : ↥L := ⟨B,l,ab⟩
  have dm : D i ∈ fin.toFinset := fin.mem_toFinset.mpr (.inr (.inr ⟨i,rfl⟩))
  obtain ⟨ad,bd,_⟩ := t i
  generalize D i = D' at dm ad bd
  change B.Adj D' at bd
  obtain ⟨y,_,e,t⟩ := g {f A,f D'}
  have yd := (t (f D') (by simp)).mp ((c D' dm B bm).mpr (bd.symm free))
  have eq := (rev (rr r) e).trans (rd r)
  have s := (G.red _ _).mp ad
  have p := (G.red _ _).mp ab
  have q := (G.red _ _).mp (bd.symm free)
  rw [← w A am D' dm] at s
  rw [← w A am B bm] at p
  rw [← w D' dm B bm] at q
  have z := (cyc s rfl (eq.symm ▸ r : Red (M.L (f A) y)) yd).1
  exact ⟨B,l,ab,(w A am B bm).symm.trans (((cyc s rfl p q).1.trans z.symm).trans eq)⟩

include free in
theorem signsAtFiniteEnd (blue : Blue b) (sm : Set.Finite {I : Vertex M | I.EndAt b})
    (a : A.EndAt (7 - b)) {d : ℕ} (r : Red d) :
    ∃ B : Vertex M, B.EndAt b ∧ A.Adj B ∧ G.label A B = d :=
  G.signsOfTriangles free blue sm (fun _ l ab ↦ mixedTriangle free blue a l ab) r

include free finite in
theorem bothSigns (blue : Blue b) (a : A.EndAt (7 - b)) {d : ℕ} (r : Red d) :
    ∃ B : Vertex M, B.EndAt b ∧ A.Adj B ∧ G.label A B = d :=
  G.signsAtFiniteEnd free blue (finite _ blue) a r

include free in
private theorem isolated (blue : Blue b) (a : A.EndAt (7 - b))
    (l : B.EndAt b) (h : H.EndAt b) (ab : A.Adj B) (ah : A.Adj H)
    (bh : ¬ B.Adj H) (diff : ¬ (G.arrow A B ↔ G.arrow A H))
    (k : K.EndAt b) (ak : A.Adj K) : ¬ B.Adj K := by
  intro bk
  have kh : ¬ K.Adj H := by
    intro e
    have f := G.cycSign ab ak bk
    have g := G.cycSign ak ah e
    clear * - f g diff
    tauto
  rcases oneMid free blue a h ah with ⟨_,m⟩|⟨_,m⟩
  · exact diff (G.singleCentre free m blue a l ab (fun e ↦ bh (e.symm free))).symm
  have bt := m.sameEnd free (br blue) (by rwa [bd blue] : B.EndAt (7 - (7 - b))) bh
  have kt := m.sameEnd free (br blue) (by rwa [bd blue] : K.EndAt (7 - (7 - b))) kh
  have s := G.transfer m (ab.symm free) bt kt bk bk (ak.symm free)
  have z := G.cycSign (ab.symm free) bk ak
  clear * - s z
  tauto

include free in
/-- The opposite neighbours either form a complete bipartite graph,
or they form an independent set with every return centred away from A. -/
theorem linkAlternatives (blue : Blue b) (a : A.EndAt (7 - b)) :
    (∀ B H : Vertex M, B.EndAt b → H.EndAt b → A.Adj B → A.Adj H →
      (B.Adj H ↔ ¬ (G.arrow A B ↔ G.arrow A H))) ∨
    ((∀ B H : Vertex M, B.EndAt b → H.EndAt b → A.Adj B → A.Adj H → ¬ B.Adj H) ∧
      ∀ B : Vertex M, B.EndAt b → A.Adj B → ¬ ∃ C, Mid A B C b) := by
  classical
  by_cases all : ∀ B H : Vertex M, B.EndAt b → H.EndAt b → A.Adj B → A.Adj H →
      ¬ (G.arrow A B ↔ G.arrow A H) → B.Adj H
  · refine .inl fun B H l h ab ah ↦ ⟨fun e ↦ ?_,all B H l h ab ah⟩
    have s := G.cycSign ab ah e
    clear * - s
    tauto
  push Not at all
  obtain ⟨B,H,l,h,ab,ah,d,bh⟩ := all
  have diff : ¬ (G.arrow A B ↔ G.arrow A H) := by clear * - d; tauto
  have none (U V : Vertex M) (u : U.EndAt b) (v : V.EndAt b) (au : A.Adj U) (av : A.Adj V) :
      ¬ U.Adj V := by
    by_cases e : G.arrow A U ↔ G.arrow A H
    · have bu := G.isolated free blue a l h ab ah bh diff u au
      exact G.isolated free blue a u l au ab (fun z ↦ bu (z.symm free))
        (fun z ↦ diff (z.symm.trans e)) v av
    have hu := G.isolated free blue a h l ah ab (fun z ↦ bh (z.symm free))
      (fun z ↦ diff z.symm) u au
    exact G.isolated free blue a u h au ah (fun z ↦ hu (z.symm free)) e v av
  refine .inr ⟨none,?_⟩
  rintro U u au ⟨_,m⟩
  obtain ⟨V,v,av,uv⟩ := m.openTriangle free blue a
  exact none U V u v au av uv

end Diagram
end RACatalog.S0N2.RA79.PageCover.Vertex
