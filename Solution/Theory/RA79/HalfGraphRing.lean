/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OrderedHalfGraph

/-! # Diagonal midpoints on aligned half-graphs -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion
variable {X : Type*} {M : code.Rep X} {x y z : ℕ → X} {a b : ℕ}

/-- The two strict triangles suffice to extract an infinite half-graph. -/
structure StrictHalf (M : code.Rep X) (x y : ℕ → X) (a b : ℕ) : Prop where
  left : BlueChain M x
  right : BlueChain M y
  red : Red a
  blue : Blue b
  early : ∀ i j, i < j → M.L (x i) (y j) = a
  late : ∀ i j, j < i → M.L (x i) (y j) = b

private theorem subChain (h : BlueChain M x) {g : ℕ → ℕ} (inc : StrictMono g) :
    BlueChain M (x ∘ g) := by
  obtain ⟨d,l,t⟩ := h
  exact ⟨d,l,fun _ _ lt ↦ t _ _ (inc lt)⟩

theorem StrictHalf.extract (h : StrictHalf M x y a b) :
    HalfGraph M (fun i ↦ x (2*i+1)) (fun i ↦ y (2*i+2)) a b :=
  ⟨subChain h.left (g := fun i ↦ 2*i+1) (by intro i j ij; dsimp; omega),
   subChain h.right (g := fun i ↦ 2*i+2) (by intro i j ij; dsimp; omega),
   h.red,h.blue,fun _ _ le ↦ h.early _ _ (by omega),fun _ _ lt ↦ h.late _ _ (by omega)⟩

theorem StrictHalf.root {p : X} (h : StrictHalf M x y a b)
    (hx : ∀ i, 0 < i → Red (M.L p (x i))) (hy : ∀ i, 0 < i → Red (M.L p (y i))) :
    AnchoredHalf M :=
  ⟨p,_,_,_,_,h.extract,fun i ↦ ⟨reverseRed M (hx _ (by omega)),reverseRed M (hy _ (by omega))⟩⟩

/-- On an aligned pair, the two other forward comparisons are red
regardless of the relative order of the chosen midpoints. -/
theorem OrderedHalfGraph.cross (h : OrderedHalfGraph M x y a b b b)
    {i j : ℕ} (lt : i < j) {u v : X}
    (yu : M.L (y i) u = b) (ux : M.L u (x i) = b)
    (yv : M.L (y j) v = b) (vx : M.L v (x j) = b) :
    Red (M.L u (x j)) ∧ Red (M.L (y i) v) :=
  ⟨diagonal M h.blue ux (h.chains _ _ lt).1 (h.late _ _ lt) yu,
   diagonal M h.blue (h.chains _ _ lt).2 yv vx (h.late _ _ lt)⟩

/-- An aligned half-graph either yields a rooted half-graph or
extends, after thinning, to a cycle of three half-graphs. -/
theorem OrderedHalfGraph.ring (h : OrderedHalfGraph M x y a b b b)
    (no : ¬ AnchoredHalf M) :
    ∃ (g : ℕ → ℕ) (w : ℕ → X) (c d e f : ℕ), StrictMono g ∧
      OrderedHalfGraph M (x ∘ g) (y ∘ g) a b b b ∧
      (∀ i, M.L (y (g i)) (w i) = b ∧ M.L (w i) (x (g i)) = b) ∧
      StrictHalf M (y ∘ g) w c d ∧ StrictHalf M w (x ∘ g) e f := by
  have half : HalfGraph M x y a b :=
    ⟨⟨b,h.blue,fun _ _ lt ↦ (h.chains _ _ lt).1⟩,
     ⟨b,h.blue,fun _ _ lt ↦ (h.chains _ _ lt).2⟩,h.red,h.blue,h.early,h.late⟩
  obtain ⟨p,v,ip,bv,m,_⟩ := half.midpointChain
  let l (x y : X) : Fin 5 := ⟨M.L x y,M.lt _ _⟩
  obtain ⟨q,⟨c,d,e,f⟩,iq,t⟩ := thin fun i j ↦
    (l (y (p i)) (v j),l (y (p j)) (v i),l (v i) (x (p j)),l (v j) (x (p i)))
  let g := p ∘ q
  let w := v ∘ q
  have inc : StrictMono g := ip.comp iq
  have eq (i j : ℕ) (lt : i < j) :
      M.L (y (g i)) (w j) = c.val ∧ M.L (y (g j)) (w i) = d.val ∧
      M.L (w i) (x (g j)) = e.val ∧ M.L (w j) (x (g i)) = f.val :=
    ⟨congrArg (fun u ↦ u.1.val) (t i j lt),congrArg (fun u ↦ u.2.1.val) (t i j lt),
     congrArg (fun u ↦ u.2.2.1.val) (t i j lt),congrArg (fun u ↦ u.2.2.2.val) (t i j lt)⟩
  have m' (i) : M.L (y (g i)) (w i) = b ∧ M.L (w i) (x (g i)) = b := m (q i)
  have cr := h.cross (inc (show 0 < 1 by decide)) (m' 0).1 (m' 0).2 (m' 1).1 (m' 1).2
  obtain ⟨u,t',s,r⟩ := eq 0 1 (by decide)
  rw [u,s] at cr
  have out (i) := half.outside (m' i).1 (m' i).2
  have bx := subChain half.left inc
  have by' := subChain half.right inc
  have bw := subChain bv iq
  have xy : StrictHalf M (x ∘ g) (y ∘ g) a b :=
    ⟨bx,by',h.red,h.blue,fun _ _ lt ↦ h.early _ _ (inc lt).le,fun _ _ lt ↦ h.late _ _ (inc lt)⟩
  have bd' : Blue d.val := by
    have nz : d.val ≠ 0 := fun z ↦ out 0 (.inr ⟨g 1,(M.eq_zero_iff _ _).mp (t'.trans z)⟩)
    have nr : ¬ Red d.val := by
      intro red
      exact no (xy.root (p := w 0)
        (fun i lt ↦ (eq _ _ lt).2.2.1.symm ▸ cr.1)
        (fun i lt ↦ reverseRed M ((eq _ _ lt).2.1.symm ▸ red)))
    unfold Blue
    unfold Red at nr
    omega
  have yz : StrictHalf M (y ∘ g) w c.val d.val :=
    ⟨by',bw,cr.2,bd',fun _ _ lt ↦ (eq _ _ lt).1,fun _ _ lt ↦ (eq _ _ lt).2.1⟩
  have bf : Blue f.val := by
    have nz : f.val ≠ 0 := fun z ↦ out 1 (.inl ⟨g 0,((M.eq_zero_iff _ _).mp (r.trans z)).symm⟩)
    have nr : ¬ Red f.val := by
      intro red
      exact no (yz.root (p := x (g 0))
        (fun i lt ↦ (half.redIff _ _).mpr (inc lt).le)
        (fun i lt ↦ reverseRed M ((eq _ _ lt).2.2.2.symm ▸ red)))
    unfold Blue
    unfold Red at nr
    omega
  exact ⟨g,w,c.val,d.val,e.val,f.val,inc,
    ⟨h.red,h.blue,h.first,h.second,fun _ _ lt ↦ h.chains _ _ (inc lt),
      fun _ _ le ↦ h.early _ _ (inc.monotone le),fun _ _ lt ↦ h.late _ _ (inc lt)⟩,
    m',yz,⟨bw,bx,cr.1,bf,fun _ _ lt ↦ (eq _ _ lt).2.2.1,fun _ _ lt ↦ (eq _ _ lt).2.2.2⟩⟩

end RACatalog.S0N2.RA79
