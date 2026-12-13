/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FiniteExits
import Solution.Theory.RA79.FiniteCycle

/-! # Excluding the three-profile case outside a finite set in 79₈₃ -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OffFinite

variable {X : Type*} {M : code.Rep X} {E : Finset X} {k : X → Fin 3}
  {u : Bool} {i j r : Fin 3}

private def AlmostExit (M : code.Rep X) (E : Finset X) (k : X → Fin 3)
    (u : Bool) (i j : Fin 3) :=
  ∃ F : Finset X, E ⊆ F ∧ ∀ ⦃x⦄, x ∉ F → k x = i → Exits M E k u j x

private theorem reverseMissing (m : Missing M E k u i j) : Missing M E k (!u) j i := by
  obtain ⟨F,sub,h⟩ := m
  exact ⟨F,sub,fun _ _ ox oy hx hy xy ↦ h oy ox hy hx (by simpa using back (u := !u) xy)⟩

variable (c : Cut M E k) (proper : OffFinite M E k) (s : c.Stable)

include proper in
/-- A missing direction forces exits in the other direction on a cofinite set. -/
private theorem forceExit (ij : i ≠ j) (m : Missing M E k u i j) :
    AlmostExit M E k (!u) i j := by
  obtain ⟨F,sub,h⟩ := m
  obtain ⟨G,fg,test⟩ := (proper.enlarge sub).blueTest
  refine ⟨G,sub.trans fg,fun x gx xi ↦ ?_⟩
  have ne : k x ≠ j := by omega
  obtain ⟨y,fy,yj,nr⟩ := test gx j ne
  have nz : M.L x y ≠ 0 := fun e ↦ ne ((congrArg k ((M.eq_zero_iff _ _).mp e)).trans yj)
  have lt : M.L x y < 5 := M.lt _ _
  have nf := h (fun t ↦ gx (fg t)) fy xi yj
  refine ⟨ne,fun t ↦ gx (fg (sub t)),y,fun t ↦ fy (sub t),yj,?_⟩
  unfold Red at nr
  cases u <;> simp [flow] at nf ⊢ <;> omega

include proper in
/-- If one colour fills an exit block up to finitely many exceptions, then
points of another colour with both signs to that colour cannot belong to it. -/
private theorem missingOfBlock (ij : i ≠ j) (jr : j ≠ r)
    (b : Block M (Exits M E k u i)) (e : AlmostExit M E k u r i) :
    Missing M E k u j i := by
  obtain ⟨F,sub,all⟩ := e
  obtain ⟨G,fg,test⟩ := (proper.enlarge sub).signs
  have eg := sub.trans fg
  refine ⟨G,eg,fun x y gx gy xj yi xy ↦ ?_⟩
  have ex : Exits M E k u i x :=
    ⟨by omega,fun t ↦ gx (eg t),y,fun t ↦ gy (eg t),yi,xy⟩
  obtain ⟨d,rd,miss⟩ := b x ex
  obtain ⟨z,fz,zr,xz⟩ := test gx r (by omega) d rd
  exact miss z (all fz zr) xz

include proper in
/-- Two ordinary points of the same colour agreeing on E cannot both
lack exits to the other colours. A bracket distinguishes them outside E. -/
private theorem eitherTest (u : Bool) (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r) :
    ∃ F : Finset X, E ⊆ F ∧ ∀ ⦃x⦄, x ∉ F → k x = r →
      Exits M E k u i x ∨ Exits M E k u j x := by
  classical
  let A := {x | x ∉ E ∧ k x = r ∧ ¬ (Exits M E k u i x ∨ Exits M E k u j x)}
  let f (x : A) (e : E) : Fin 5 := ⟨_,M.lt x.val e.val⟩
  have inj : Function.Injective f := by
    rintro ⟨x,ox,hx,_⟩ ⟨y,oy,hy,no⟩ eq
    apply Subtype.ext
    change x = y
    by_contra ne
    obtain ⟨z,xz,yz⟩ := bracket M (.inl rfl) (blue u) ne
    have oz : z ∉ E := by
      intro m
      have same : M.L x z = M.L y z := congrArg Fin.val (congrFun eq ⟨z,m⟩)
      have := blue u
      omega
    have := proper ox oz (.inl xz)
    apply no
    by_cases h : k z = i
    · exact .inl ⟨by omega,oy,z,oz,h,yz⟩
    exact .inr ⟨by omega,oy,z,oz,by omega,yz⟩
  have fin : A.Finite := Set.finite_coe_iff.mp (Finite.of_injective _ inj)
  refine ⟨E ∪ fin.toFinset,Finset.subset_union_left,fun x m h ↦ ?_⟩
  by_contra no
  exact m (Finset.mem_union_right _ (fin.mem_toFinset.mpr
    ⟨fun t ↦ m (Finset.mem_union_left _ t),h,no⟩))

namespace Cut

include proper s in
private theorem firstExit (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (low : ∀ x y, c.profile u x y ↔ (x = j ∧ y = i) ∨ (x = r ∧ y = j))
    (high : ∀ x y, c.profile (!u) x y ↔ x = r ∧ y = i) :
    AlmostExit M E k u r i := by
  have pj := (low r j).mpr (.inr ⟨rfl,rfl⟩)
  obtain ⟨F,sub,test⟩ := eitherTest proper u ij ir jr
  refine ⟨F,sub,fun z fz hz ↦ ?_⟩
  by_contra no
  have ez := (test fz hz).resolve_left no
  have b : Barrier M E k i (flow u) z :=
    ⟨by omega,ez.2.1,fun y oy hy zy ↦ no ⟨by omega,ez.2.1,y,oy,hy,zy⟩⟩
  obtain ⟨a,ra,miss⟩ := c.exitBlock proper s pj z ez
  obtain ⟨x,sx,zx⟩ := c.neighbour u z ra
  have red : Red (M.L z x) := zx.symm ▸ ra
  have n := proper b.2.1 (c.side_ne sx) red
  rcases c.kind sx with ⟨t,p,q⟩ | ⟨mx,t,p⟩
  · rcases (low _ _).mp p with ⟨_,rfl⟩ | ⟨e,_⟩
    · exact (c.isolated sx q).2 z b (reverseRed M red)
    · exact n (hz.trans e.symm)
  · have eq := ((high _ _).mp p).2
    exact miss x (c.mixedExit pj sx mx (by omega)) zx

include proper s in
theorem notThree (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (low : ∀ x y, c.profile u x y ↔ (x = j ∧ y = i) ∨ (x = r ∧ y = j))
    (high : ∀ x y, c.profile (!u) x y ↔ x = r ∧ y = i) : False := by
  obtain ⟨x,_⟩ := c.full i
  have : Nonempty X := ⟨x⟩
  have bi := c.exitBlock proper s ((low j i).mpr (.inl ⟨rfl,rfl⟩))
  have bj := c.exitBlock proper s ((low r j).mpr (.inr ⟨rfl,rfl⟩))
  have rev := c.exitBlock proper s ((high r i).mpr ⟨rfl,rfl⟩)
  have ji := missingOfBlock proper ij jr bi (c.firstExit proper s ij ir jr low high)
  have ri := missingOfBlock proper ir jr.symm rev (forceExit proper ij.symm ji)
  have ij' : AlmostExit M E k u i j := by
    simpa using forceExit proper ij (reverseMissing ji)
  have rj := missingOfBlock proper jr ir.symm bj ij'
  exact noCycle proper u ij.symm jr ir ji (by simpa using reverseMissing ri) rj

end Cut
end RACatalog.S0N2.RA79.OffFinite
