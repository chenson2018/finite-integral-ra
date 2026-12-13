/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.NeighbourPaths

/-!
# Seven steps after deleting an independent set in 79₈₃

Even if finitely many further points are deleted, any two remaining
points are at distance at most seven in the directed graph that permits
red steps both ways and blue steps only forward.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Deletion

variable {X : Type*} {M : code.Rep X} {A : X → Prop} {b : ℕ}

namespace Independent

private theorem fresh {F : Finset X} {x} (k : Blue b) (top : Extreme M F b x) :
    x ∉ F := by
  intro m
  have := top _ m
  rw [M.L_self] at this
  unfold Blue Red at *
  omega

/-- Choose a point at either extreme outside A. In the upper direction
also keep both signs of red contact outside the whole deletion. -/
private theorem endPoint (a : Independent M A) (k : Blue b) (x : X) (F : Finset X) :
    ∃ q, ¬ A q ∧ q ∉ F ∧ (Red (M.L x q) ∨ M.L x q = b) ∧ Extreme M F b q ∧
      ∀ d, Red d → ∃ s ∉ F, ¬ A s ∧ M.L q s = d := by
  classical
  have block : Block M A := fun t m ↦ ⟨1,.inl rfl,fun z n e ↦ a t z m n (.inl e)⟩
  let bad (t : X) := ∃ d, Red d ∧ ∀ y, M.L t y = d → y ∈ F ∨ A y
  have fin := finiteSide M (A := bad) F (fun _ m ↦ m) block
  obtain ⟨p,hp⟩ : ∃ p, ∀ q, M.L p q = 1 → ¬ A q := by
    by_cases e : ∃ p, A p
    · obtain ⟨p,m⟩ := e
      exact ⟨p,fun q f n ↦ a p q m n (.inl f)⟩
    exact ⟨x,fun q _ n ↦ e ⟨q,n⟩⟩
  let G := insert x (F ∪ fin.toFinset)
  obtain ⟨q,pq,top⟩ := extreme M (.inl rfl) k p G
  have out := fresh k top
  have good : ¬ bad q := fun m ↦ out (by simp [G,m])
  unfold bad at good
  push Not at good
  exact ⟨q,hp _ pq,fun m ↦ out (by simp [G,m]),top _ (by simp [G]),
    fun t m ↦ top t (by simp [G,m]),fun d r ↦ by obtain ⟨s,e,m,n⟩ := good d r; exact ⟨s,m,n,e⟩⟩

end Independent

open Independent in
theorem independentBound (a : Independent M A) {B : X → Prop}
    (small : Set.Finite {x | B x ∧ ¬ A x}) {x y : X} (ox : ¬ B x) (oy : ¬ B y) :
    ∃ n ≤ 7, OutsideWalk M B 3 x n y := by
  classical
  let F := small.toFinset
  have keep {s} (m : s ∉ F) (n : ¬ A s) : ¬ B s := fun b ↦ m (small.mem_toFinset.mpr ⟨b,n⟩)
  obtain ⟨q,aq,fq,xq,_,many⟩ := endPoint a (.inl rfl) x F
  obtain ⟨r,ar,fr,yr,_,contacts⟩ := endPoint a (.inr rfl) y F
  have bq := keep fq aq
  have br := keep fr ar
  have start : OutsideWalk M B 3 x 1 q := .snoc .nil ox bq xq
  have last : OutsideWalk M B 3 r 1 y :=
    .snoc .nil br oy (yr.imp (reverseRed M) (flip M (.inr rfl)))
  obtain ⟨p,pf,ap,rp⟩ := contacts 1 (.inl rfl)
  obtain ⟨z,zf,az,rz⟩ := contacts 2 (.inr rfl)
  let D := insert p (insert z (insert r F))
  obtain ⟨t,qt,low⟩ := extreme M (.inl rfl) (.inr rfl) q D
  have tf : t ∉ F := fun m ↦ fresh (.inr rfl) low (by simp [D,m])
  have tr := low r (by simp [D])
  by_cases at' : A t
  case neg =>
    have bt := keep tf at'
    exact ⟨4,by decide,OutsideWalk.append M
      (.snoc (.snoc start bq bt (.inl (.inl qt))) bt br
        (tr.imp (reverseRed M) (flip M (.inr rfl)))) last⟩
  obtain ⟨u,uf,au,qu⟩ := many 1 (.inl rfl)
  obtain ⟨v,vf,av,qv⟩ := many 2 (.inr rfl)
  let G := insert t (insert q (insert u (insert v F)))
  obtain ⟨h,rh,hi⟩ := extreme M (.inl rfl) (.inl rfl) r G
  have sub : F ⊆ G := fun _ m ↦ by simp [G,m]
  by_cases ah : A h
  case neg =>
    have bh := keep (fun m ↦ fresh (.inl rfl) hi (sub m)) ah
    exact ⟨4,by decide,OutsideWalk.append M
      (.snoc (.snoc start bq bh (hi _ (by simp [G]))) bh br
        (.inl (reverseRed M (.inl rh)))) last⟩
  -- A directed red path through q cannot be entirely red to h.
  obtain ⟨s,bs,n,bn,walk,sh⟩ :
      ∃ s, ¬ B s ∧ ∃ n ≤ 2, OutsideWalk M B 3 x n s ∧ M.L s h = 3 := by
    rcases hi q (by simp [G]) with eq|eq
    · rcases hi v (by simp [G]) with vh|vh
      · have vu := rev (.inr rfl) qv
        have uh : M.L u h = 3 := (hi u (by simp [G])).resolve_left
          fun p ↦ Sum.noPath vu qu vh eq p
        exact ⟨u,keep uf au,2,by decide,.snoc start bq (keep uf au) (.inl (.inl qu)),uh⟩
      exact ⟨v,keep vf av,2,by decide,.snoc start bq (keep vf av) (.inl (.inr qv)),vh⟩
    exact ⟨q,bq,1,by decide,start,eq⟩
  obtain ⟨j,bj,k,bk,back,tj⟩ :
      ∃ j, ¬ B j ∧ ∃ k ≤ 2, OutsideWalk M B 3 j k y ∧ M.L t j = 3 := by
    rcases tr with e|e
    · rcases low z (by simp [D]) with f|f
      · have pt := (low p (by simp [D])).resolve_left
          fun m ↦ Sum.noPath (rev (.inr rfl) rz) rp f e m
        exact ⟨p,keep pf ap,2,by decide,last.cons (keep pf ap) br
          (.inl (reverseRed M (.inl rp))),flip M (.inr rfl) pt⟩
      exact ⟨z,keep zf az,2,by decide,last.cons (keep zf az) br
        (.inl (reverseRed M (.inr rz))),flip M (.inr rfl) f⟩
    exact ⟨r,br,1,by decide,last,flip M (.inr rfl) e⟩
  have th := (hi t (by simp [G])).resolve_left (a t h at' ah)
  have ne : h ≠ t := by rintro rfl; rw [M.L_self] at th; contradiction
  obtain ⟨l,hl,tl⟩ := bracket M (.inl rfl) (.inr rfl) ne
  have lt := flip M (.inr rfl) tl
  have lf : l ∉ F := by
    intro m
    have g := low l (by simp [D,m])
    unfold Red at g
    omega
  have bl := keep lf (fun e ↦ a h l ah e (.inl hl))
  obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) (.inl hl)
  have wf : w ∉ F := by
    intro m
    have e := hi _ (sub m)
    rw [flip M (.inl rfl) hw] at e
    unfold Red at e
    omega
  have bw := keep wf fun e ↦ a t w at' e (diagonal M (.inl rfl) th hw wl lt)
  have sw := or_iff_not_imp_left.mpr (step M (.inl rfl) sh hw)
  have lj := or_iff_not_imp_left.mpr (step M (.inl rfl) lt tj)
  exact ⟨n+3+k,by omega,OutsideWalk.append M
    (.snoc (.snoc (.snoc walk bs bw sw) bw bl (.inr wl)) bl bj lj) back⟩

end RACatalog.S0N2.RA79
