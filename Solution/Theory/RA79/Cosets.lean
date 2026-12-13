/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Wings
import Mathlib.Tactic.Abel

/-!
# An independent side of a recurrent separator is a coset

The proof uses the shift of H into a single part of the wall, and both
directions of the translation rule. Closure under x + (y - z) says that
H is a coset of its group of periods.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Recurrent

variable {X : Type*} [AddCommGroup X] {M : code.Rep X} (P : Recurrent M)
  (tr : TranslationInvariant M) (ind : Independent M P.H)

private theorem otherSign {d e : ℕ} (rd : Red d) (re : Red e) (ne : e ≠ d) :
    e = 3-d := by unfold Red at *; omega

/-- If a wall point is sent into H by every displacement from H to L,
two such reflections show that all differences in L are periods of H. -/
private theorem reflectTwice {w : X} (fix : ∀ l h, P.L l → P.H h → P.H (w + (l - h))) :
    ∀ x y z, P.H x → P.L y → P.L z → P.H (x + (y - z)) := by
  intro x y z hx ly lz
  rw [show x + (y - z) = w + (y - (w + (z - x))) by abel]
  exact fix _ _ ly (fix _ _ lz hx)

include tr

private theorem lowTransfer {d r} (rd : Red d) (into : ∀ h, P.H h → P.Wing d (h + r))
    (per : ∀ x y z, P.H x → P.L y → P.L z → P.H (x + (y - z))) :
    ∀ x y z, P.H x → P.H y → P.H z → P.H (x + (y - z)) := by
  obtain ⟨l,_,ll,_⟩ := P.extremes ∅
  intro x y z hx hy hz
  by_cases mv : ∃ h, P.H h ∧ P.Moves P.L (h - l) d
  · obtain ⟨h,_,act⟩ := mv
    rw [show x + (y - z) = x + ((y + r+(h - l)) - (z + r+(h - l))) by abel]
    exact per _ _ _ hx (act.2 _ (into y hy)) (act.2 _ (into z hz))
  have rule (h) (hh : P.H h) : P.Moves P.L (h - l) (3-d) := by
    obtain ⟨e,me⟩ := P.moveLow tr ll hh
    rwa [← otherSign rd me.1 (fun eq ↦ mv ⟨h,hh,eq ▸ me⟩)]
  obtain ⟨w,_,wing,_⟩ := P.tips (rule _ hx).1
  rw [show x + (y - z) = x + ((w + (y - l)) - (w + (z - l))) by abel]
  exact per _ _ _ hx ((rule y hy).2 _ wing) ((rule z hz).2 _ wing)

include ind

theorem coset : ∀ x y z, P.H x → P.H y → P.H z → P.H (x + (y - z)) := by
  obtain ⟨d,r,rd,into⟩ := P.intoWing tr ind
  by_cases iso : ∃ u, P.W u ∧ ∀ v, P.W v → ¬ Red (M.L u v)
  · obtain ⟨u,wu,no⟩ := iso
    apply P.lowTransfer tr rd into
    apply P.reflectTwice (w := u)
    intro l h ll hh
    obtain ⟨e,re,act⟩ := P.moveHigh tr ll hh
    exact act u ⟨wu,fun v wv eq ↦ no v wv (eq.symm ▸ re)⟩
  by_cases yes : ∃ l h, P.L l ∧ P.H h ∧ P.Moves P.H (l - h) d
  · obtain ⟨l,h,ll,hh,mv⟩ := yes
    have anchored (y z) (hy : P.H y) (hz : P.H z) : P.H (h + (y - z)) := by
      have ex : ∃ u, P.W u ∧ Red (M.L (z + r) u) := by
        by_contra! n
        exact iso ⟨_,(into z hz).1,n⟩
      obtain ⟨u,wu,s⟩ := ex
      have neq := (into z hz).2 _ wu
      have ud : M.L u (z + r) = d := by
        rw [M.L_conv sound.lawful (z + r) u]
        rcases rd with rfl | rfl <;> rcases s with e | e <;>
          first | exact (neq e).elim | rw [e]; rfl
      rw [show h + (y - z) = h + ((y + r) - (z + r)) by abel]
      exact P.shiftWing tr ind ll hh mv (into z hz) wu ud _ (into y hy)
    intro x y z hx hy hz
    rw [show x + (y - z) = h + ((h + (y - z)) - (h + (h - x))) by abel]
    exact anchored _ _ (anchored _ _ hy hz) (anchored _ _ hh hx)
  have opp : Red (3-d) := by unfold Red at *; omega
  obtain ⟨w,_,wing,_⟩ := P.tips opp
  apply P.lowTransfer tr rd into
  apply P.reflectTwice (w := w)
  intro l h ll hh
  obtain ⟨e,me⟩ := P.moveHigh tr ll hh
  have eq := otherSign rd me.1 (fun eq ↦ yes ⟨l,h,ll,hh,eq ▸ me⟩)
  exact me.2 _ (eq.symm ▸ wing)

end RACatalog.S0N2.RA79.Recurrent
