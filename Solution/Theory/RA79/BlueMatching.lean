/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PairSamples

/-! # Joint red comparisons and frequent red pairs -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter
variable {X : Type*} {M : code.Rep X} {b : ℕ} {H L : Ultrafilter X}

def JointRed (M : code.Rep X) (H L : Ultrafilter X) : Prop :=
  ∃ d, Red d ∧ Joint M H L d

theorem jointRed_iff : JointRed M H L ↔
    ∃ᶠ p in (H : Filter X) ×ˢ (L : Filter X), Red (M.L p.1 p.2) := by
  let F := (H : Filter X) ×ˢ (L : Filter X)
  constructor
  · rintro ⟨d,r,D,rfl,rfl,e⟩ m
    obtain ⟨s,a,t,c,h⟩ := eventually_prod_iff.mp m
    obtain ⟨p,eq,u,v⟩ := (e.and ((pull a).and (pull c))).exists
    apply h u v
    change Red (M.L p.1 p.2)
    rwa [eq]
  · intro m
    let G := F ⊓ principal {p | Red (M.L p.1 p.2)}
    have ne : G.NeBot := frequently_iff_neBot.mp m
    let D := Ultrafilter.of G
    have sub : (D : Filter _) ≤ F := (Ultrafilter.of_le G).trans inf_le_left
    have fst : D.map Prod.fst = H := Ultrafilter.eq_of_le (tendsto_fst.mono_left sub)
    have snd : D.map Prod.snd = L := Ultrafilter.eq_of_le (tendsto_snd.mono_left sub)
    have r : ∀ᶠ p : X × X in D, Red (M.L p.1 p.2) :=
      (Ultrafilter.of_le G) (mem_inf_principal.mpr (Eventually.of_forall fun _ t ↦ t))
    have u : ∀ᶠ p : X × X in D, ∃ d : Fin 5, Red d.val ∧ M.L p.1 p.2 = d.val :=
      r.mono fun _ t ↦ ⟨⟨_,M.lt _ _⟩,t,rfl⟩
    obtain ⟨d,v⟩ := Ultrafilter.eventually_exists_iff.mp u
    obtain ⟨_,a,_⟩ := v.exists
    exact ⟨_,a,D,fst,snd,v.mono fun _ t ↦ t.2⟩

end RACatalog.S0N2.RA79.PairSamples
