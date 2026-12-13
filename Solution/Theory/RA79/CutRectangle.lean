/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.TailBound
public import Solution.Theory.RA79.CutFree

/-!
# Red rectangles at both extremes of an independent separator

No threshold can make both tails return at every point. Hence
arbitrarily high tests witness the rectangle alternative, on each
side in its corresponding orientation.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {L H W : X → Prop} {x y z : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (lx : L x) (wy : W y) (hz : H z)

def Rectangle (M : code.Rep X) (H W : X → Prop) (b : ℕ) (p : X) :=
  ∃ d t u, Red d ∧ M.L p t = d ∧ M.L p u = 3 - d ∧
    ∀ h w, M.L p h = d → M.L t h = b → M.L p w = 3 - d → M.L u w = b →
      H h ∧ W w ∧ M.L h w = d

include k cov cut ind apart disj lx wy hz

theorem missingTail (G : Finset X) :
    ∃ p, Between M L W b G p ∧ ¬ Both M L W b p := by
  by_contra! all
  obtain ⟨a,w⟩ := (infiniteBetween k cov cut ind lx wy
    (fun e ↦ apart x lx (e ▸ wy)) hz (fun e ↦ disj z hz (e ▸ wy)) G).nonempty
  exact noIteration k cov cut ind apart disj hz G w fun p h ↦ closedOfBoth k G p (all p h)

theorem rectangles (G : Finset X) :
    Set.Infinite {p | Between M L W b G p ∧ ¬ Both M L W b p ∧
      ¬ IntervalEdge.Flat M p ∧ Rectangle M H W b p} := by
  classical
  have ne : y ≠ z := fun e ↦ disj z hz (e ▸ wy)
  obtain ⟨E,rule⟩ := bothOrRectangle k cov cut ind wy hz ne
  obtain ⟨D,flat⟩ := bothOfFlat k cov cut ind wy hz ne
  intro fin
  let T := G ∪ E ∪ D ∪ fin.toFinset
  obtain ⟨p,⟨l,⟨u,w,hi,up⟩,ex⟩,no⟩ := missingTail k cov cut ind apart disj lx wy hz T
  have hit (F : Finset X) (sub : F ⊆ T) : Between M L W b F p :=
    ⟨l,⟨u,w,fun i m ↦ hi i (sub m),up⟩,ex⟩
  have mem : p ∈ fin.toFinset := by
    apply fin.mem_toFinset.mpr
    refine ⟨hit G (by intro i m; simp [T,m]),no,
      fun g ↦ no (flat p (hit D (by intro i m; simp [T,m])) g),?_⟩
    exact (rule p (hit E (by intro i m; simp [T,m]))).resolve_left no
  have h := hi p (by simp [T,mem])
  rw [flip M k up] at h
  unfold Blue Red at *
  omega

end RACatalog.S0N2.RA79.IndependentCut
