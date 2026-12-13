/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Bridge
public import Solution.Theory.RA79.AnchorSquare
public import Solution.Theory.RA79.Signed

/-! # A common neighbour at the bend of a red path across a bridge -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {A B C D H : Vertex M} {b d e : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
theorem bendCommon (r : Red d)
    (pair : ∀ F : Finset X, ∃ x ∉ F, ∃ y ∉ F, M.L y x = d ∧
      (∀ t ∈ F, A.val t ↔ Red (M.L t x)) ∧ (∀ t ∈ F, B.val t ↔ Red (M.L t y)))
    (T : Vertex M) (a : A.Adj T) (b : B.Adj T) :
    A.Inside T (3 - d) ∧ B.Inside T d := by
  classical
  obtain ⟨U,u⟩ := A.property.contactTest free T.property
  obtain ⟨V,v⟩ := B.property.contactTest free T.property
  have both (F : Finset X) : ∃ x ∉ F, ∃ y ∉ F, T.val x ∧ T.val y ∧ M.L y x = d ∧
      (∀ t ∈ F, A.val t ↔ Red (M.L t x)) ∧ (∀ t ∈ F, B.val t ↔ Red (M.L t y)) := by
    obtain ⟨x,o,y,k,e,f,g⟩ := pair (F ∪ U ∪ V)
    have tx := (u x (fun h ↦ o (by simp [h])) (fun t h ↦ f t (by simp [h]))).mpr a
    have ty := (v y (fun h ↦ k (by simp [h])) (fun t h ↦ g t (by simp [h]))).mpr b
    exact ⟨x,fun h ↦ o (by simp [h]),y,fun h ↦ k (by simp [h]),tx,ty,e,
      fun t h ↦ f t (by simp [h]),fun t h ↦ g t (by simp [h])⟩
  constructor
  · intro F
    obtain ⟨x,o,y,_,tx,ty,e,f,_⟩ := both F
    exact ⟨x,o,⟨tx,y,ty,rev r e⟩,f⟩
  intro F
  obtain ⟨x,_,y,k,tx,ty,e,_,g⟩ := both F
  exact ⟨y,k,⟨ty,x,tx,e⟩,g⟩

include free in
/-- The internal directions exclude the bend from both ends of the hole.
The second middle contains both ends, so its block excludes the bend too. -/
theorem Bridge.bend (m : Bridge A B C b d) (n : Bridge A H D b e)
    (blue : Blue b) (cd : C.Adj D) (r : Red d) :
    ∃ Z : Vertex M, Z.Adj B ∧ Z.Adj H ∧ ¬ Z.Adj A ∧ ¬ Z.Adj C ∧ ¬ Z.Adj D ∧
      Z.Inside B (3 - d) ∧
      (∀ T : Vertex M, A.Adj T → Z.Adj T → A.Inside T (3 - d) ∧ Z.Inside T d) ∧
      (∀ T : Vertex M, Z.Adj T → C.Adj T → Z.Inside T (3 - d) ∧ C.Inside T d) := by
  classical
  let P (z : X) := B.InternalAt (3 - d) z ∧ H.val z ∧ ¬ A.val z ∧ ¬ C.val z ∧ ¬ D.val z
  have sample (E : Finset X) : ∃ z ∉ E, P z ∧ ∃ l ∉ E, ∃ w ∉ E,
      M.L z l = d ∧ M.L w z = d ∧
      (∀ x ∈ E, A.val x ↔ Red (M.L x l)) ∧ (∀ x ∈ E, C.val x ↔ Red (M.L x w)) := by
    have ca := m.second.acrossCover free (rr r) m.cover m.first.adjacent
    have noW : ¬ C.Inside A d := fun h ↦ Inside.opposed free m.first h r
    have noL : ¬ A.Inside C (3 - d) := fun h ↦ Inside.opposed free ca h (rr r)
    obtain ⟨F,f⟩ := (forcesNotOfNotFrom noW).both
      (observe free (Set.toFinite ({A,B,D} : Set (Vertex M))) C)
    obtain ⟨G,g⟩ := (forcesNotOfNotFrom noL).both
      (observe free (Set.toFinite ({C,D} : Set (Vertex M))) A)
    obtain ⟨l,lo,_,_,w,wo,_,_,wl,t⟩ := m.sample (F ∪ G ∪ E)
    obtain ⟨nw,u⟩ := f w (fun h ↦ wo (by simp [h])) (fun x h ↦ (t x (by simp [h])).2.2)
    obtain ⟨nl,v⟩ := g l (fun h ↦ lo (by simp [h])) (fun x h ↦ (t x (by simp [h])).1)
    have ne : w ≠ l := by
      rintro rfl
      rw [M.L_self] at wl
      unfold Blue at blue
      omega
    obtain ⟨z,wz,zl⟩ := redPath M r ne (fun h ↦ by unfold Blue at blue; unfold Red at r; omega)
    have az : ¬ A.val z := fun h ↦ nw ⟨(u A (by simp)).mpr (m.first.adjacent.symm free),z,h,wz⟩
    have cz : ¬ C.val z := fun h ↦ nl ⟨(v C (by simp)).mpr m.first.adjacent,z,h,rev r zl⟩
    have dz : ¬ D.val z := by
      intro h
      obtain ⟨k,s,a⟩ := D.property.allFrom.block z h
      have := a w ((u D (by simp)).mpr cd)
      have := a l ((v D (by simp)).mpr n.first.adjacent)
      have := rev r wz
      unfold Red at r s
      omega
    have bz := ((m.cover z).resolve_left az).resolve_right cz
    have hz := ((n.cover z).resolve_left az).resolve_right dz
    have p : P z := ⟨⟨bz,w,(u B (by simp)).mpr (m.second.adjacent.symm free),rev r wz⟩,
      hz,az,cz,dz⟩
    refine ⟨z,fun h ↦ az ((t z (Finset.mem_union_right _ h)).1.mpr (zl.symm ▸ r)),
      p,l,fun h ↦ lo (by simp [h]),w,fun h ↦ wo (by simp [h]),zl,wz,
      fun x h ↦ (t x (by simp [h])).1,fun x h ↦ (t x (by simp [h])).2.2⟩
  choose z zo zp rest using sample
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨S,_,test⟩ := cluster (fun F x ↦ Red (M.L x (z F))) U
  have pick (F : Finset X) : ∃ G, F ⊆ G ∧ ∀ x ∈ F, S x ↔ Red (M.L x (z G)) :=
    (((eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)).and (test F)).exists
  have s : From M S P := by
    intro F
    obtain ⟨G,h,t⟩ := pick F
    exact ⟨_,fun k ↦ zo G (h k),zp G,t⟩
  let Z : Vertex M := ⟨S,s.limit⟩
  have inside : Z.Inside B (3 - d) := by
    intro F
    obtain ⟨z,o,p,t⟩ := s F
    exact ⟨z,o,p.1,t⟩
  obtain ⟨F,f⟩ := observe free (Set.toFinite ({A,C,D,H} : Set (Vertex M))) Z
  obtain ⟨z,o,⟨_,hz,az,cz,dz⟩,t⟩ := s F
  have u := f z o t
  refine ⟨Z,inside.adjacent,(u H (by simp)).mp hz,mt (u A (by simp)).mpr az,
    mt (u C (by simp)).mpr cz,mt (u D (by simp)).mpr dz,inside,
    bendCommon free r ?_,bendCommon free r ?_⟩
  · intro E
    obtain ⟨G,h,v⟩ := pick E
    obtain ⟨l,k,_,_,zl,_,a,_⟩ := rest G
    exact ⟨l,fun m ↦ k (h m),_,fun m ↦ zo G (h m),zl,fun x m ↦ a x (h m),v⟩
  intro E
  obtain ⟨G,h,v⟩ := pick E
  obtain ⟨_,_,w,k,_,wz,_,c⟩ := rest G
  exact ⟨_,fun m ↦ zo G (h m),w,fun m ↦ k (h m),wz,v,fun x m ↦ c x (h m)⟩

include free in
theorem Bridge.pathOfSign (m : Bridge A B C b d) (n : Bridge A H D b e)
    (blue : Blue b) (cd : C.Adj D) (r : Red d) :
    ∃ Z : Vertex M, Z.Adj B ∧ Z.Adj H ∧ ¬ Z.Adj A ∧ ¬ Z.Adj C ∧ ¬ Z.Adj D ∧
      Z.Inside B (3 - d) := by
  obtain ⟨Z,zb,zh,za,zc,zd,i,_⟩ := m.bend free n blue cd r
  exact ⟨Z,zb,zh,za,zc,zd,i⟩

include free in
theorem Bridge.path (m : Bridge A B C b 1) (n : Bridge A H D b 2)
    (blue : Blue b) (cd : C.Adj D) :
    ∃ Z : Vertex M, Z.Adj B ∧ Z.Adj H ∧ ¬ Z.Adj A ∧ ¬ Z.Adj C ∧ ¬ Z.Adj D ∧ Z.Inside B 2 :=
  m.pathOfSign free n blue cd (.inl rfl)

end RACatalog.S0N2.RA79.PageCover.Vertex
