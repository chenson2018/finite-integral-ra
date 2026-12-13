/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.RootMixedGap
public import Solution.Theory.RA79.RootCorners

/-! # Simultaneous roots of finite samples beyond the last gap -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion IntervalEdge

variable {X : Type*} {M : code.Rep X} {p : X} {x y : ℕ → X} {a b c d : ℕ}

/-- At a root with finitely many exceptional neighbours, discard a fixed
prefix of the chains. Every finite sample then has infinitely many
simultaneous pages blue to the original root. -/
theorem OrderedRoot.many (o : OrderedRoot M p x y a b c d) (f : (Gaps M p).Finite) :
    ∃ N : ℕ, ∀ F : Finset ℕ, (∀ i ∈ F, N < i) →
      Set.Infinite {q | ¬ Red (M.L p q) ∧ p ≠ q ∧ ∀ i ∈ F, Page M (x i) (y i) q} := by
  classical
  have eq : c = d := by_contra fun ne ↦ o.mixedGaps ne f
  subst d
  obtain ⟨N,avoid⟩ := o.avoidGaps f
  refine ⟨N,fun F after small ↦ ?_⟩
  have r := o.red
  have k := o.first
  have Xp (i) := (o.anchor i).1
  have Yp (i) := rev r (o.anchor i).2
  let G := insert (N + 1) F
  -- Each column has a blue contact in the next row. All selected rows
  -- have a blue contact in column zero.
  let E := insert (y 0) (small.toFinset ∪ G.image x ∪ G.image y ∪ G.image (x ∘ Nat.succ))
  obtain ⟨u,v,l,m,uv,hi,lo⟩ := oppositeCorners f r k E
  obtain ⟨q,uq,qv⟩ := middle M k (show Red (M.L u v) from uv.symm ▸ r)
  have ex (i) (g : i ∈ G) : x i ∈ E := by simp [E,Finset.mem_image_of_mem x g]
  have ey (i) (g : i ∈ G) : y i ∈ E := by simp [E,Finset.mem_image_of_mem y g]
  have page (i) (g : i ∈ G) : Page M (x i) (y i) q := by
    have ni : N < i := by
      rcases Finset.mem_insert.mp g with rfl|h
      · omega
      exact after _ h
    obtain ⟨fx,fy⟩ := avoid i ni
    have xy : Red (M.L (x i) (y i)) := (o.early i i le_rfl).symm ▸ r
    have low (j) (h : y j ∈ E) :=
      (flip M (br k) ((lo _ h).resolve_left (comparable M (rr r) (Yp j) m))).trans (bd k)
    have high (j) (h : x j ∈ E) := (hi _ h).resolve_left (comparable M r (Xp j) l)
    have t : x (i + 1) ∈ E := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem (x ∘ Nat.succ) g))
    have j := (Xp i).trans (rd r).symm
    have xv := rayFinite f (convexOfNotMem (rr r) j fx) (rr r) (br k) j (Yp i) xy
      (Yp 0) (fun h ↦ rb h o.blue (o.late i 0 (by omega))) m
      (flip M k (o.chains 0 i (by omega)).2) (flip M k (low 0 (Finset.mem_insert_self _ _)))
    have yu := rayFinite f (convexOfNotMem r (Yp i) fy) r k (Yp i) (Xp i)
      (reverseRed M xy) (Xp (i + 1))
      (fun h ↦ rb (reverseRed M h) o.blue (o.late (i + 1) i (by omega))) l
      (o.chains i (i + 1) (by omega)).1 (high _ t)
    exact ⟨diagonal M k (high _ (ex i g)) uq qv
      ((flip M (br k) ((lo _ (ex i g)).resolve_left xv)).trans (bd k)),
      diagonal M k ((hi _ (ey i g)).resolve_left yu) uq qv (low _ (ey i g))⟩
  have edge := page (N + 1) (Finset.mem_insert_self _ _)
  have xq := (cyc r (o.early _ _ le_rfl) edge.1 edge.2).1
  have nr := comparable M (rr r) (rev r (Xp (N + 1))) xq
  have ne : p ≠ q := by
    intro e
    rw [← e,rev r l] at uq
    exact rb (rr r) k uq
  have mem : q ∈ small.toFinset := small.mem_toFinset.mpr
    ⟨nr,ne,fun i h ↦ page i (Finset.mem_insert_of_mem h)⟩
  have bad := hi q (by simp [E,mem])
  rw [flip M k uq] at bad
  unfold Blue Red at *
  omega

end RACatalog.S0N2.RA79
