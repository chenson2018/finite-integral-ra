/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CentreSign
public import Solution.Theory.RA79.FiniteCentre

/-! # The bend of a red path through a hole at a centre -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {A I J : Vertex M} {b : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
/-- A hole between the middle and the centre gives a limit of bends.
The two legs fix the internal directions at each common neighbour. -/
theorem Mid.returnBend (G : Diagram M) (m : Mid I J A b) (blue : Blue b)
    (i : I.EndAt (7 - b)) (j : J.EndAt b) :
    ∃ Z : Vertex M, (∀ T : Vertex M, A.Adj T → I.Adj T → ¬ Z.Adj T) ∧ ¬ Z.Adj I ∧ ¬ Z.Adj A ∧
      Z.Adj J ∧ Z.Inside J (G.label I J) ∧
      (∀ T : Vertex M, A.Adj T → Z.Adj T →
        A.Inside T (G.label I J) ∧ Z.Inside T (3 - G.label I J)) ∧
      (∀ T : Vertex M, Z.Adj T → I.Adj T →
        Z.Inside T (G.label I J) ∧ I.Inside T (3 - G.label I J)) := by
  classical
  have r := (G.red _ _).mp m.left
  obtain ⟨D,id,jd,_⟩ := mixedTriangle free blue i j m.left
  have ij : Arc G (G.arrow I J) I J := ⟨m.left,Iff.rfl⟩
  have di := ij.prev free (id.symm free) (jd.symm free)
  have ia : Forces M I.val (A.InternalAt (G.label I J)) := by
    rw [← G.labels di.edge ij.edge (di.sign.trans ij.sign.symm)]
    exact G.forceInternal free m.centre.cover ij.edge m.right di.edge (jd.symm free)
  have ia' := ia.fromLimit I.property
  obtain ⟨E,e⟩ := ia
  have sample (F : Finset X) : ∃ z ∉ F, ¬ A.val z ∧ ∃ a ∉ F, ∃ l ∉ F,
      M.L a z = G.label I J ∧ M.L z l = G.label I J ∧
      (∀ x ∈ F, A.val x ↔ Red (M.L x a)) ∧ (∀ x ∈ F, I.val x ↔ Red (M.L x l)) := by
    obtain ⟨l,a,z,lo,u,ao,v,az,zl⟩ := m.holePath free r (E ∪ F)
    have al := e l (fun h ↦ lo (by simp [h])) (fun x h ↦ u x (by simp [h]))
    have miss : ¬ A.val z := by
      intro h
      have g := rev r zl
      have f := al.sign r h (g.symm ▸ rr r)
      omega
    exact ⟨z,fun h ↦ miss ((v z (by simp [h])).mpr (reverseRed M (az.symm ▸ r))),
      miss,a,fun h ↦ ao (by simp [h]),l,fun h ↦ lo (by simp [h]),az,zl,
      fun x h ↦ v x (by simp [h]),fun x h ↦ u x (by simp [h])⟩
  choose z zo zm rest using sample
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨S,_,test⟩ := cluster (fun F x ↦ Red (M.L x (z F))) U
  have pick (F : Finset X) : ∃ H, F ⊆ H ∧ ∀ x ∈ F, S x ↔ Red (M.L x (z H)) :=
    (((eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)).and (test F)).exists
  have s : From M S (fun x ↦ ¬ A.val x) := by
    intro F
    obtain ⟨H,h,t⟩ := pick F
    exact ⟨_,fun w ↦ zo H (h w),zm H,t⟩
  let Z : Vertex M := ⟨S,s.limit⟩
  have za : ¬ Z.Adj A := by
    obtain ⟨F,f⟩ := Z.property.contactTest free A.property
    obtain ⟨x,o,p,t⟩ := s F
    exact mt (f x o t).mpr p
  have first := bendCommon (A := Z) (B := A) free r (by
    intro F
    obtain ⟨H,h,v⟩ := pick F
    obtain ⟨a,o,_,_,az,_,u,_⟩ := rest H
    exact ⟨_,fun w ↦ zo H (h w),a,fun w ↦ o (h w),az,v,fun x w ↦ u x (h w)⟩)
  have second := bendCommon (A := I) (B := Z) free r (by
    intro F
    obtain ⟨H,h,v⟩ := pick F
    obtain ⟨_,_,l,o,_,zl,_,u⟩ := rest H
    exact ⟨l,fun w ↦ o (h w),_,fun w ↦ zo H (h w),zl,fun x w ↦ u x (h w),v⟩)
  have zi : ¬ Z.Adj I := fun h ↦ Inside.opposed free
    ia' (first I h (m.right.symm free)).2 r
  have zj : Z.Adj J := by_contra fun h ↦ za (m.covers free zi h)
  have notAll (T : Vertex M) (at' : A.Adj T) (it : I.Adj T) : ¬ Z.Adj T := by
    intro zt
    obtain ⟨U,u⟩ := A.property.contactTest free T.property
    obtain ⟨V,v⟩ := I.property.contactTest free T.property
    obtain ⟨W,w⟩ := Z.property.contactTest free T.property
    obtain ⟨H,h,t⟩ := pick (U ∪ V ∪ W)
    obtain ⟨a,o,l,p,az,zl,x,y⟩ := rest H
    have ta := (u a (fun m ↦ o (h (by simp [m])))
      (fun b m ↦ x b (h (by simp [m])))).mpr at'
    have tl := (v l (fun m ↦ p (h (by simp [m])))
      (fun b m ↦ y b (h (by simp [m])))).mpr it
    have tz := (w _ (fun m ↦ zo H (h (by simp [m])))
      (fun b m ↦ t b (by simp [m]))).mpr zt
    obtain ⟨d,g,f⟩ := T.property.allFrom.block _ tz
    have := f a ta
    have := f l tl
    have := rev r az
    unfold Red at g r
    omega
  exact ⟨Z,notAll,zi,za,zj,(second J m.left zj).2,
    fun T a z ↦ (first T z a).symm,fun T z i ↦ (second T i z).symm⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
