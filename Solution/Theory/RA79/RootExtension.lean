/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HalfGraphRing
public import Solution.Theory.RA79.HalfContacts
public import Solution.Theory.RA79.FiniteCopies

/-! # A shared limiting neighbour yields a rooted half-graph in an extension -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Filter PageCover
universe u
variable {X : Type u} {M : code.Rep X}

/-- A label-preserving extension containing a half-graph with a common red
neighbour. Every finite subconfiguration must already occur in the original base. -/
def RootInExtension (M : code.Rep X) :=
  ∃ (Y : Type u) (R : code.Rep Y) (e : X → Y), Function.Injective e ∧
    (∀ x y, R.L (e x) (e y) = M.L x y) ∧ FiniteCopies M R ∧ AnchoredHalf R

theorem AnchoredHalf.extension (h : AnchoredHalf M) : RootInExtension M :=
  ⟨X,M,id,Function.injective_id,fun _ _ ↦ rfl,FiniteCopies.refl,h⟩

/-- Keep both chains inside C while realizing the asymmetric contact.
A single point of the ultrapower then sees both chains in red. -/
theorem PageCover.commonSuccessor {A B C : X → Prop}
    (a : From M A (fun z ↦ B z ∧ C z)) (b : From M B (fun z ↦ ¬ A z ∧ C z))
    (c : Limit M C) : RootInExtension M := by
  classical
  have keep {D E : X → Prop} (h : From M D (fun z ↦ E z ∧ C z)) :
      Samples M D E (fun _ ↦ C) := by
    intro F
    obtain ⟨z,o,⟨t,s⟩,q⟩ := h F
    exact ⟨z,o,t,q,s⟩
  obtain ⟨x,y,r,k,d,l,_,_,h,m,_⟩ := (keep a).asymmetric (keep b)
  choose z _ hit using c
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let R := Extension.rep M U
  let e : X → Germ (U : Filter (Finset X)) X := Germ.const
  let p : Germ (U : Filter (Finset X)) X := Germ.ofFun z
  have old (s t) : R.L (e s) (e t) = M.L s t := Extension.preserves M U s t
  have inj : Function.Injective e := fun s t eq ↦ (M.eq_zero_iff s t).mp
    ((old s t).symm.trans ((R.eq_zero_iff _ _).mpr eq))
  have red (t) (ct : C t) : Red (R.L (e t) p) := by
    have mem : ∀ᶠ F in (U : Filter (Finset X)), t ∈ F :=
      ((eventually_ge_atTop ({t} : Finset X)).filter_mono (Ultrafilter.of_le _)).mono
        fun _ sub ↦ sub (Finset.mem_singleton_self t)
    obtain ⟨F,u,v⟩ := (mem.and (Extension.labels M U (fun _ ↦ t) z)).exists
    exact (congrArg Red v).mp ((hit F t u).mp ct)
  refine ⟨_,R,e,inj,old,Extension.copies M U,p,e ∘ x,e ∘ y,r,k,?_,
    fun i ↦ ⟨red _ (m i).1,red _ (m i).2⟩⟩
  exact ⟨⟨d,h.first,fun i j lt ↦ (old _ _).trans (h.chains i j lt).1⟩,
    ⟨l,h.second,fun i j lt ↦ (old _ _).trans (h.chains i j lt).2⟩,
    h.red,h.blue,fun i j le ↦ (old _ _).trans (h.early i j le),
    fun i j lt ↦ (old _ _).trans (h.late i j lt)⟩

end RACatalog.S0N2.RA79
