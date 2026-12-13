/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Splitters

/-!
# Uniform red signs at lower realizations in 79₈₃

In a frame without a half-graph, take a lower realization x, an upper red
contact h and a blue return h < v < x. A red path v → g → x of the same sign
as x → h cannot pass through the wall, by the prescribed sign there.
If g were in H, a second blue return g < w < x would give a second matching
with the same lower endpoints and opposite sign. The two matchings would
force a blue square with a forbidden red diagonal. Thus g lies in L.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Frame

variable {X : Type*} {M : code.Rep X} (P : Frame M)

/-- Two returns with the same lower endpoint and opposite red signs. -/
private structure Fork (x h v g w : X) : Prop where
  first : P.Across x h v
  second : P.Across x g w
  linked : M.L v g = M.L x h
  opposite : M.L g x = M.L x h

private theorem pair (u z : ℕ → X) (y : ℕ → X) (r : ∀ i, P.Across (u i) (z i) (y i))
    (off : ∀ a b : ℕ → X, (a = u ∨ a = z ∨ a = y) → (b = u ∨ b = z ∨ b = y) →
      ∀ i j k l, i ≠ j → k ≠ l → (Red (M.L (a i) (b j)) ↔ Red (M.L (a k) (b l))))
    (low : ∀ i j, i < j → M.L (z i) (u j) = 7 - P.b)
    (wall : ∀ i j, i < j → Red (M.L (y i) (u j)))
    (nz : ¬ Red (M.L (z 0) (z 1))) :
    ∀ i j, i ≠ j → M.L (u i) (z j) = P.b ∧
      M.L (z i) (y j) = M.L (u i) (z i) ∧ M.L (y j) (u i) = M.L (u i) (z i) := by
  have xh (i j) (ij : i ≠ j) : M.L (u i) (z j) = P.b := by
    have n := P.cut _ _ (r j).right (r i).left
    have nonzero : M.L (z j) (u i) ≠ 0 := by
      intro zero
      have e := (M.eq_zero_iff _ _).mp zero
      have := P.fh _ (r j).right
      rw [e,P.fl _ (r i).left] at this
      omega
    have nr : ¬ Red (M.L (z j) (u i)) := by
      rw [off z u (.inr (.inl rfl)) (.inl rfl) j i 0 1 ij.symm (by decide),low _ _ (by decide)]
      have := P.blue
      unfold Red
      omega
    have limit : M.L (z j) (u i) < 5 := M.lt _ _
    have := P.blue
    unfold Red at nr
    have t : M.L (z j) (u i) = 7-P.b := by omega
    rw [flip M (show 7-P.b = 3 ∨ 7-P.b = 4 by omega) t]
    omega
  have yz : Red (M.L (y 0) (z 1)) := by
    by_contra n
    have vh (i j) (ne : i ≠ j) : M.L (y i) (z j) = P.b :=
      step M P.blue (r i).down (xh _ _ ne)
        (fun s ↦ n ((off y z (.inr (.inr rfl)) (.inr (.inl rfl)) i j 0 1 ne (by decide)).mp s))
    exact nz (diagonal M P.blue (r 0).up (vh 0 1 (by decide)) (r 1).up (vh 1 0 (by decide)))
  intro i j ne
  have uy := reverseRed M ((off y u (.inr (.inr rfl)) (.inl rfl) j i 0 1 ne.symm
    (by decide)).mpr (wall 0 1 (by decide)))
  have zy := reverseRed M ((off y z (.inr (.inr rfl)) (.inr (.inl rfl)) j i 0 1 ne.symm
    (by decide)).mpr yz)
  refine ⟨xh i j ne,?_⟩
  rcases (r i).red with e | e
  · rw [e]
    exact redTriangle M e uy zy
  · have f : M.L (z i) (u i) = 1 := by rw [M.L_conv sound.lawful (u i) (z i),e]; rfl
    obtain ⟨xz,zy⟩ := redTriangle M f zy uy
    rw [M.L_conv sound.lawful (y j) (z i),M.L_conv sound.lawful (u i) (y j),zy,xz,e]
    exact ⟨rfl,rfl⟩

private theorem noPair {x h v g w : ℕ → X} (r : ∀ i, P.Fork (x i) (h i) (v i) (g i) (w i))
    (a : ∀ i j, i ≠ j → M.L (x i) (h j) = P.b ∧
      M.L (h i) (v j) = M.L (x i) (h i) ∧ M.L (v j) (x i) = M.L (x i) (h i))
    (b : ∀ i j, i ≠ j → M.L (x i) (g j) = P.b ∧
      M.L (g i) (w j) = M.L (x i) (g i) ∧ M.L (w j) (x i) = M.L (x i) (g i)) : False := by
  have p := a 0 1 (by decide)
  have q := b 1 0 (by decide)
  have h0 : M.L (x 1) (w 0) = M.L (x 1) (h 1) := by
    rw [M.L_conv sound.lawful (w 0) (x 1),q.2.2,
      ← M.L_conv sound.lawful (x 1) (g 1)]
    exact (r 1).opposite
  have wh := step M P.blue (r 0).second.down p.1
    (comparable M (r 1).first.red h0 rfl)
  have vg := step M P.blue (r 1).first.down q.1
    (sameRed M (by rw [p.2.2]; exact (r 0).first.red) (p.2.2.trans (r 0).opposite.symm))
  have wv := diagonal M P.blue wh (r 1).first.up vg (r 0).second.up
  have t : M.L (g 1) (v 1) = M.L (x 1) (g 1) := by
    rw [M.L_conv sound.lawful (v 1) (g 1),(r 1).linked,← (r 1).opposite,
      ← M.L_conv sound.lawful (g 1) (x 1)]
  exact comparable M (r 1).second.red q.2.1 t wv

variable (none : ∀ x y a b, ¬ HalfGraph M x y a b)

include none in
/-- A second red contact of opposite sign in H cannot also receive the
first sign from a blue return point of the first contact. -/
theorem noForkTest : ∃ F : Finset X, ∀ x h v g, P.Across x h v →
    (∀ t ∈ F, M.L t x = P.f t) →
    M.L v g = M.L x h → M.L g x = M.L x h → ¬ P.H g := by
  classical
  by_contra! fail
  let good (p : Fin 5 → X) := P.Fork (p 0) (p 1) (p 2) (p 3) (p 4)
  let rel (p q : Fin 5 → X) := (∀ u w, p u ≠ q w) ∧ ∀ u, M.L (p u) (q 0) = P.f (p u)
  have many (F : Finset (Fin 5 → X)) (_ : ∀ p ∈ F, good p) :
      ∃ q, good q ∧ ∀ p ∈ F, rel p q := by
    let G := F.biUnion (fun p ↦ Finset.univ.image p)
    obtain ⟨x,h,v,g,r,e,u,d,hg⟩ := fail G
    have red : Red (M.L g x) := by rw [d]; exact r.red
    obtain ⟨w,gw,wx⟩ := middle M P.blue red
    have ww := ((P.cover w).resolve_left (fun l ↦ P.cut g w hg l gw)).resolve_left
      (fun a ↦ P.cut w x a r.left wx)
    have s : P.Across x g w := ⟨r.left,hg,ww,reverseRed M red,gw,wx⟩
    let q (u : Fin 5) := if u = 0 then x else if u = 1 then h else if u = 2 then v else
      if u = 3 then g else w
    have fresh {h v} (r : P.Across x h v) : x ∉ G ∧ h ∉ G ∧ v ∉ G := by
      have := P.blue
      refine ⟨?_,?_,?_⟩
      · intro t
        have z := (e x t).trans (P.fl _ r.left)
        rw [M.L_self] at z
        omega
      · intro t
        have z := (e h t).trans (P.fh _ r.right)
        have rz := reverseRed M r.red
        unfold Red at rz
        omega
      · intro t
        have z := e v t
        have rv := P.fw _ r.wall
        have := r.down
        have := P.blue
        unfold Red at rv
        omega
    have free (u : Fin 5) : q u ∉ G := by
      have cases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl
      · exact (fresh r).1
      · exact (fresh r).2.1
      · exact (fresh r).2.2
      · exact (fresh s).2.1
      · exact (fresh s).2.2
    refine ⟨q,⟨r,s,u,d⟩,fun p hp ↦ ?_⟩
    have mem (u) : p u ∈ G := Finset.mem_biUnion.mpr
      ⟨p,hp,Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
    exact ⟨fun u w h ↦ free w (h ▸ mem u),fun u ↦ e _ (mem u)⟩
  obtain ⟨p,rows,rel⟩ := exists_seq_of_forall_finset_exists good rel many
  let c (i j : ℕ) (u w : Fin 5) : Fin 5 := ⟨M.L (p i u) (p j w),M.lt _ _⟩
  obtain ⟨g,d,inc,hom⟩ := thin c
  let q (u : Fin 5) (i : ℕ) := p (g i) u
  have eq (u w) (i j) (lt : i < j) : M.L (q u i) (q w j) = (d u w).val :=
    congrArg (fun f ↦ (f u w).val) (hom i j lt)
  have pos (u w) : 0 < (d u w).val := Nat.pos_of_ne_zero fun e ↦
    (rel _ _ (inc (show 0 < 1 by decide))).1 u w
      ((M.eq_zero_iff _ _).mp ((eq u w 0 1 (by decide)).trans e))
  have nr (u) : ¬ Red (d u u).val := by
    intro red
    exact comparable M red (eq u u 0 1 (by decide)) (eq u u 0 2 (by decide))
      (by rw [eq u u 1 2 (by decide)]; exact red)
  have blue (u) : BlueChain M (q u) := by
    have z := pos u u
    have t := nr u
    unfold Red at t
    exact ⟨_,by omega,eq u u⟩
  have symm (u w) := halfGraphSymmetry none (blue u) (blue w) (pos u w) (pos w u) (eq u w) (eq w u)
  have off (u w) (i j) (ne : i ≠ j) :
      Red (M.L (q u i) (q w j)) ↔ Red (d u w).val := by
    rcases ne.lt_or_gt with lt | gt
    · rw [eq _ _ _ _ lt]
    · rw [symm u w,← eq _ _ j i gt]
      exact ⟨reverseRed M,reverseRed M⟩
  have r (i) : P.Fork (q 0 i) (q 1 i) (q 2 i) (q 3 i) (q 4 i) := rows _
  have col (u i j) (lt : i < j) : M.L (q u i) (q 0 j) = P.f (q u i) := (rel _ _ (inc lt)).2 u
  have projection (s t : Fin 5) (a : ∀ i, P.Across (q 0 i) (q s i) (q t i)) :=
    P.pair (q 0) (q s) (q t) a (by
      rintro _ _ (rfl|rfl|rfl) (rfl|rfl|rfl) i j k l ij kl <;>
        rw [off _ _ _ _ ij,off _ _ _ _ kl])
      (fun i j lt ↦ (col s i j lt).trans (P.fh _ (a i).right))
      (fun i j lt ↦ by rw [col t i j lt]; exact P.fw _ (a i).wall)
      (mt (off s s 0 1 (by decide)).mp (nr s))
  exact P.noPair r (projection 1 2 fun i ↦ (r i).first) (projection 3 4 fun i ↦ (r i).second)

include none in
/-- The across sign from x occurs in reverse on a red contact within L.
The contact can be chosen to complete a specified two-step path from v. -/
theorem backContactTest : ∃ F : Finset X, ∀ x h v, P.Across x h v →
    (∀ t ∈ F, M.L t x = P.f t) →
    ∃ g, P.L g ∧ M.L v g = M.L x h ∧ M.L g x = M.L x h := by
  classical
  obtain ⟨A,cut⟩ := P.noForkTest none
  obtain ⟨B,sign⟩ := P.acrossTest none
  refine ⟨A ∪ B,fun x h v r e ↦ ?_⟩
  have lt := M.lt x h
  obtain ⟨g,vg,gx⟩ := M.wit v x (M.L x h) (M.L x h) lt lt (by
    rw [r.down]
    rcases r.red with a|a <;> rcases P.blue with b|b <;> rw [a,b] <;> decide)
  have nh := cut x h v g r (fun t l ↦ e _ (Finset.mem_union_left _ l)) vg gx
  have nw : ¬ P.W g := by
    intro wg
    obtain ⟨u,_,q⟩ := P.frequent {v,g}
    exact comparable M r.red vg
      ((q v (by simp)).trans (sign x h v r (fun t l ↦ e _ (Finset.mem_union_right _ l))))
      (by rw [q g (by simp)]; exact P.fw g wg)
  exact ⟨g,(P.cover g).resolve_right (not_or.mpr ⟨nh,nw⟩),vg,gx⟩

include none in
/-- Every sufficiently accurate x has contacts on both sides of the cut.
All red contacts from x in H have the sign opposite those in L. -/
theorem uniformTest : ∃ F : Finset X, ∀ x, P.L x → (∀ t ∈ F, M.L t x = P.f t) →
    ∃ a, Red a ∧ (∃ h, P.H h ∧ M.L x h = a) ∧ (∃ g, P.L g ∧ M.L g x = a) ∧
      (∀ h, P.H h → Red (M.L x h) → M.L x h = a) ∧
      ∀ g, P.L g → Red (M.L x g) → M.L g x = a := by
  obtain ⟨F,back⟩ := P.backContactTest none
  refine ⟨F,fun x lx e ↦ ?_⟩
  obtain ⟨h,v,r⟩ := P.across x lx
  obtain ⟨g,lg,_,gx⟩ := back x h v r e
  have low (y) (ly : P.L y) (ry : Red (M.L x y)) : M.L y x = M.L x h := by
    obtain ⟨a,ra,miss⟩ := P.low x lx
    have rg : Red (M.L x g) := reverseRed M (by rw [gx]; exact r.red)
    have eq : M.L x y = M.L x g := by
      have := miss y ly
      have := miss g lg
      unfold Red at ra rg ry
      omega
    rw [M.L_conv sound.lawful x y,eq,← M.L_conv sound.lawful x g,gx]
  refine ⟨_,r.red,⟨h,r.right,rfl⟩,⟨g,lg,gx⟩,?_,low⟩
  intro z hz rz
  obtain ⟨w,zw,wx⟩ := middle M P.blue (reverseRed M rz)
  have ww := ((P.cover w).resolve_left (fun l ↦ P.cut z w hz l zw)).resolve_left
    (fun u ↦ P.cut w x u lx wx)
  obtain ⟨y,ly,_,yx⟩ := back x z w ⟨lx,hz,ww,rz,zw,wx⟩ e
  exact yx.symm.trans (low y ly (reverseRed M (by rw [yx]; exact rz)))

end RACatalog.S0N2.RA79.Frame
