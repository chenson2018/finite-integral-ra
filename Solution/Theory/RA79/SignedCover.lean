/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndTargetMaps
import Mathlib.Data.Fintype.Pigeonhole

/-! # At least five signed columns, without any assumption on alternation

Choose one outgoing target U and one incoming target V at each point.
The red triangle inequalities alone prevent the use of four names.
The targets need not come from a common end, or even from probes.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter PageCover PageCover.Probe
variable {X I : Type*} {M : code.Rep X}

namespace SignedCover

private theorem five [Fintype I] (a b c d e : I)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) : 5 ≤ Fintype.card I := by
  classical
  have h : ({a,b,c,d,e} : Finset I).card = 5 := by
    simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de]
  exact h ▸ Finset.card_le_univ _

/-- A repeated pair of targets forces five distinct names. The blue
edge to the mixed witness permits both a common red successor and a
directed red path, so one works whether or not the targets overlap. -/
theorem ofRepeated [Fintype I] (U V : X → I) (sep : ∀ x, U x ≠ V x)
    (edge : ∀ x y, M.L x y = 1 → U x ≠ U y ∧ V x ≠ V y ∧ U x ≠ V y)
    {x y : X} (ne : x ≠ y) (u : U x = U y) (v : V x = V y) :
    5 ≤ Fintype.card I := by
  obtain ⟨z,xz,yz⟩ := bracket M (.inl rfl) (.inl rfl) ne
  obtain ⟨a,b,c⟩ := edge x z xz
  rw [u] at a c
  rw [v] at b
  by_cases h : V y = U z
  · obtain ⟨t,yt,tz⟩ := M.wit y z 1 1 (by decide) (by decide) (by rw [yz]; decide)
    obtain ⟨f,g,i⟩ := edge y t yt
    obtain ⟨j,k,l⟩ := edge t z tz
    rw [h] at g
    exact five (U y) (U z) (V z) (U t) (V t)
      a c f i (sep z) j.symm g l.symm k.symm (sep t)
  obtain ⟨t,yt,tz⟩ := M.wit y z 1 2 (by decide) (by decide) (by rw [yz]; decide)
  have zt : M.L z t = 1 := by rw [M.L_conv sound.lawful t z,tz]; rfl
  obtain ⟨_,g,i⟩ := edge y t yt
  obtain ⟨_,k,l⟩ := edge z t zt
  exact five (U y) (V y) (U z) (V z) (V t)
    (sep y) a c i h b g (sep z) l k

theorem lower [Nonempty X] [Fintype I] (U V : X → I) (sep : ∀ x, U x ≠ V x)
    (edge : ∀ x y, M.L x y = 1 → U x ≠ U y ∧ V x ≠ V y ∧ U x ≠ V y) :
    5 ≤ Fintype.card I := by
  obtain ⟨root⟩ := ‹Nonempty X›
  have : Infinite X := catalogInfinite (sound.saturated_networkOfRep M) root
  obtain ⟨x,y,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite fun x ↦ (U x,V x)
  exact ofRepeated U V sep edge ne (congrArg Prod.fst e) (congrArg Prod.snd e)


open Deletion EndColumn

/-- The probes may come from different ends, and neither freshness
nor uniqueness of the chosen targets is required. -/
theorem probes [Nonempty X] [Fintype I] (p : I → Probe M)
    (outgoing : ∀ x, ∃ i, col (p i) x = 1)
    (incoming : ∀ x, ∃ i, col (p i) x = 2) : 5 ≤ Fintype.card I := by
  choose u out using outgoing
  choose v inc using incoming
  apply lower (M := M) u v
  · intro x e
    have h := out x
    rw [e,inc] at h
    contradiction
  intro x y h
  have law (i : I) (a : Red (col (p i) x)) (b : Red (col (p i) y)) :
      col (p i) x = 2 ∧ col (p i) y = 1 := by
    obtain ⟨j,l,r⟩ := ((read (p i) x).and (read (p i) y)).exists
    rw [← l] at a
    rw [← r] at b
    rw [← l,← r]
    exact cyc (.inl rfl) h a b
  refine ⟨fun e ↦ ?_,fun e ↦ ?_,fun e ↦ ?_⟩
  · have t := out x
    rw [e] at t
    exact absurd ((law _ (.inl t) (.inl (out y))).1.symm.trans t) (by decide)
  · have t := inc x
    rw [e] at t
    exact absurd ((law _ (.inr t) (.inr (inc y))).2.symm.trans (inc y)) (by decide)
  have t := out x
  rw [e] at t
  exact absurd ((law _ (.inl t) (.inr (inc y))).1.symm.trans t) (by decide)

end SignedCover

/-- Either end needs five distinct signed columns, independently of
the other end and even if there is interleaving. -/
theorem EndColumn.five_le [Nonempty X] {b : ℕ} (k : Deletion.Blue b)
    [Fintype (EndColumn.Index M b)] : 5 ≤ Fintype.card (EndColumn.Index M b) :=
  SignedCover.probes EndColumn.pick (EndColumn.attain k (.inl rfl))
    (EndColumn.attain k (.inr rfl))

end RACatalog.S0N2.RA79
