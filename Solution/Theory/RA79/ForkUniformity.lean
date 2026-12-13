/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Transfers
public import Solution.Theory.RA79.Cones

/-!
# Failure of uniform extension over forks in 79₈₃

Fix a centre x and a red direction. Take high neighbours h of that
sign and return along h < w < x. On the blue future of x the limiting
red neighbourhoods of h,w are two blocks covering a non-block. A point
outside the second gives a red contact with h, even for arbitrarily high
h. In the reverse order a point outside the first gives a blue comparison
with an arbitrarily low neighbour. These two extensions are incompatible
over a single ordered fork.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X) {a : ℕ}

/-- In a signed neighbourhood of x some pair b < h has a point u
above x but below b, red to h. -/
theorem highFork (x : X) (ra : Red a) :
    ∃ b h u, M.L x b = a ∧ M.L x h = a ∧ M.L b h = 3 ∧
      M.L x u = 3 ∧ M.L u b = 3 ∧ Red (M.L u h) := by
  classical
  obtain ⟨A,B,_,bb,cov,sample⟩ := twoAbove M (.inl rfl) x ra
  obtain ⟨u,xu,nu⟩ : ∃ u, M.L x u = 3 ∧ ¬ B u := by
    by_contra! all
    apply notBlockAbove M (.inl rfl) x
    intro v xv
    obtain ⟨d,r,m⟩ := bb v (all v xv)
    exact ⟨d,r,fun t xt ↦ m _ (all t xt)⟩
  obtain ⟨b,xb,ub⟩ := mixed M (.inl rfl) xu ra
  obtain ⟨h,_,xh,hi,_,_,agree⟩ := sample {u,b}
  exact ⟨b,h,u,xb,xh,(hi b (by simp)).resolve_left (comparable M ra xb xh),xu,ub,
    (agree u (by simp)).1.mpr ((cov u xu).resolve_right nu)⟩

/-- For either sign of contact, another ordered pair l < q in the
same signed neighbourhood has a point t below x but above l, with
that contact at q. -/
theorem lowFork (x : X) (ra : Red a) {d : ℕ} (rd : Red d) :
    ∃ l q t, M.L x l = a ∧ M.L x q = a ∧ M.L l q = 3 ∧
      M.L t x = 3 ∧ M.L l t = 3 ∧ M.L t q = d := by
  classical
  obtain ⟨A,_,ba,_,_,sample⟩ := twoAbove M (.inr rfl) x ra
  obtain ⟨t,xt,nt⟩ : ∃ t, M.L x t = 4 ∧ ¬ A t := by
    by_contra! all
    apply notBlockAbove M (.inr rfl) x
    intro v xv
    obtain ⟨e,r,m⟩ := ba v (all v xv)
    exact ⟨e,r,fun z xz ↦ m _ (all z xz)⟩
  have al : a < code.k := by unfold Red at ra; change a < 5; omega
  have dl : d < code.k := by unfold Red at rd; change d < 5; omega
  obtain ⟨q,xq,qt⟩ := M.wit x t a (code.conv d) al (sound.lawful.conv_lt dl)
    (by rw [xt]; rcases ra with rfl | rfl <;> rcases rd with rfl | rfl <;> decide)
  obtain ⟨l,_,xl,lo,_,_,agree⟩ := sample {t,q}
  have tl := (lo t (by simp)).resolve_left (fun r ↦ nt ((agree t (by simp)).1.mp r))
  have ql := (lo q (by simp)).resolve_left (comparable M ra xq xl)
  exact ⟨l,q,t,xl,xq,flip M (.inr rfl) ql,flip M (.inr rfl) xt,flip M (.inr rfl) tl,
    by rw [M.L_conv sound.lawful q t,qt,sound.lawful.conv_conv dl]⟩

/-- Even with the centre fixed, two ordered pairs of signed neighbours
have different sets of one-point extensions. -/
theorem distinctForks (x : X) (ra : Red a) :
    ∃ b h l q t, M.L x b = a ∧ M.L x h = a ∧ M.L b h = 3 ∧
      M.L x l = a ∧ M.L x q = a ∧ M.L l q = 3 ∧
      M.L t x = 3 ∧ M.L l t = 3 ∧ Red (M.L t q) ∧
      ¬ ∃ v, M.L x v = M.L x t ∧ M.L b v = M.L l t ∧ M.L h v = M.L q t := by
  obtain ⟨b,h,u,xb,xh,bh,xu,ub,uh⟩ := highFork M x ra
  obtain ⟨l,q,t,xl,xq,lq,tx,lt,tq⟩ := lowFork M x ra uh
  refine ⟨b,h,l,q,t,xb,xh,bh,xl,xq,lq,tx,lt,tq.symm ▸ uh,?_⟩
  rintro ⟨v,xv,bv,hv⟩
  have vx : M.L v x = 3 := by
    rw [M.L_conv sound.lawful x v,xv,← M.L_conv sound.lawful x t,tx]
  have vh : M.L v h = M.L u h := by
    rw [M.L_conv sound.lawful h v,hv,← M.L_conv sound.lawful q t,tq]
  exact sameRed M uh vh.symm (diagonal M (.inl rfl) ub (bv.trans lt) vx xu)

/-- Uniform extension fails over forks alone, in either red direction. -/
theorem noForkTransfer [Nonempty X] (ra : Red a) : ¬ Transfers M a a 3 := by
  intro fork
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨b,h,l,q,t,xb,xh,bh,xl,xq,lq,_,_,_,miss⟩ := distinctForks M x ra
  exact miss (fork x b h x l q t xb xh bh xl xq lq)

/-- At each root, neither signed neighbourhood admits a transitive
action on its increasing pairs by network automorphisms. Even arbitrary
label-preserving self-maps fixing the root cannot move all such pairs. -/
theorem catalogDistinctForks {N : AtomicNetwork ra79 X} (sat : N.Saturated)
    (x : X) (ra : Red a) :
    let R := sound.repOfNetwork sat
    ∃ b h l q, R.L x b = a ∧ R.L x h = a ∧ R.L b h = 3 ∧
      R.L x l = a ∧ R.L x q = a ∧ R.L l q = 3 ∧
      ¬ ∃ f : X → X, f x = x ∧ f l = b ∧ f q = h ∧
        ∀ i j, R.L (f i) (f j) = R.L i j := by
  intro R
  obtain ⟨b,h,l,q,t,xb,xh,bh,xl,xq,lq,_,_,_,miss⟩ := distinctForks R x ra
  refine ⟨b,h,l,q,xb,xh,bh,xl,xq,lq,?_⟩
  rintro ⟨f,fx,fl,fq,map⟩
  exact miss ⟨f t,by simpa only [fx] using map x t,by rw [← fl,map],by rw [← fq,map]⟩

end RACatalog.S0N2.RA79
