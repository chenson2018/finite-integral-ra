/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Arrows
public import Solution.Theory.RA79.Cones

/-!
# Deleting a signed neighbourhood in 79₈₃

Even after deleting a point and all its neighbours of one red sign, the
remaining red graph is not bipartite. In a proper four-colouring the
arrows of either sign from any one class must reach at least two classes.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

variable {X : Type*} (M : code.Rep X) {d : ℕ}

theorem redPath (rd : Red d) {x y : X} (ne : x ≠ y) (miss : M.L x y ≠ d) :
    ∃ z, M.L x z = d ∧ M.L z y = d := by
  have nz := mt (M.eq_zero_iff _ _).mp ne
  have lt : M.L x y < 5 := M.lt _ _
  have bound : d < code.k := by change d < 5; unfold Red at rd; omega
  apply M.wit _ _ d d bound bound
  have possible : M.L x y = 1 ∨ M.L x y = 2 ∨ M.L x y = 3 ∨ M.L x y = 4 := by omega
  rcases rd with rfl | rfl <;> rcases possible with e | e | e | e <;>
    first | exact (miss e).elim | rw [e]; decide

/-- Each signed red neighbourhood is a maximal independent set. -/
theorem fullSign {x : X} (rd : Red d) {B : X → Prop} (ind : Independent M B)
    (sub : ∀ y, M.L x y = d → B y) (y : X) : B y ↔ M.L x y = d := by
  refine ⟨fun by' ↦ ?_,sub _⟩
  by_contra n
  by_cases e : x = y
  · subst y
    obtain ⟨t,xt,_⟩ := extreme M rd (.inl rfl) x ∅
    exact ind x t by' (sub _ xt) (xt.symm ▸ rd)
  obtain ⟨z,xz,zy⟩ := redPath M rd e n
  exact ind z y (sub _ xz) by' (zy.symm ▸ rd)

/-- Any two distinct neighbours of x of the other sign are joined by a
red path of length two avoiding x and the entire signed neighbourhood. -/
theorem bypassSign (rd : Red d) {x u v : X} (ux : M.L u x = d)
    (vx : M.L v x = d) (ne : u ≠ v) :
    ∃ z, z ≠ x ∧ ¬ Red (M.L x z) ∧ M.L u z = d ∧ M.L z v = d := by
  have nr := sameRed M (x := u) (y := v) (ux.symm ▸ rd) (ux.trans vx.symm)
  obtain ⟨z,uz,zv⟩ := redPath M rd ne fun e ↦ nr (e.symm ▸ rd)
  refine ⟨z,?_,comparable M rd ux uz,uz,zv⟩
  rintro rfl
  rw [M.L_conv sound.lawful v z,vx] at zv
  rcases rd with rfl | rfl <;> contradiction

theorem deleteSign (x : X) (rd : Red d) :
    ¬ ColoursOn M (fun y ↦ y ≠ x ∧ M.L x y ≠ d) 2 := by
  have : Nonempty X := ⟨x⟩
  rintro ⟨k,proper⟩
  have other (u) (ux : M.L u x = d) : u ≠ x ∧ M.L x u ≠ d := by
    constructor
    · rintro rfl
      rw [M.L_self] at ux
      unfold Red at rd
      omega
    · rw [M.L_conv sound.lawful u x,ux]
      rcases rd with rfl | rfl <;> decide
  obtain ⟨v,xv,_⟩ := extreme M (show Red (3-d) by unfold Red at *; omega) (.inl rfl) x ∅
  have vx : M.L v x = d := by
    rw [M.L_conv sound.lawful x v,xv]
    rcases rd with rfl | rfl <;> rfl
  have all (u) (ux : M.L u x = d) : k u = k v := by
    by_cases e : u = v
    · rw [e]
    obtain ⟨z,zx,n,uz,zv⟩ := bypassSign M rd ux vx e
    have outside : z ≠ x ∧ M.L x z ≠ d := ⟨zx,fun e ↦ n (e.symm ▸ rd)⟩
    have := proper u z (other _ ux) outside (uz.symm ▸ rd)
    have := proper z v outside (other _ vx) (zv.symm ▸ rd)
    omega
  let f (y) : Fin 3 := if M.L x y = d then 2 else
    if M.L x y = 0 then ⟨1-(k v).val,by omega⟩ else ⟨(k y).val,by omega⟩
  have centre (y) (r : Red (M.L x y)) : f x ≠ f y := by
    by_cases e : M.L x y = d
    · unfold f
      rw [M.L_self,e]
      intro eq; split_ifs at eq <;> simp only [Fin.ext_iff] at eq <;> unfold Red at * <;> omega
    have a := all y (by rw [M.L_conv sound.lawful x y]; rcases r with t | t <;>
      rcases rd with rfl | rfl <;> first | contradiction | rw [t]; rfl)
    unfold f
    rw [M.L_self]
    intro eq; split_ifs at eq <;> simp only [Fin.ext_iff] at eq <;> unfold Red at * <;> omega
  apply noProperThree M f
  intro y z r eq
  by_cases hy : y = x
  · subst y
    exact centre z r eq
  by_cases hz : z = x
  · subst z
    exact centre y (reverseRed M r) eq.symm
  have xy := mt (M.eq_zero_iff x y).mp (Ne.symm hy)
  have xz := mt (M.eq_zero_iff x z).mp (Ne.symm hz)
  unfold f at eq
  simp only [ite_eq_right xy,ite_eq_right xz] at eq
  split_ifs at eq with a b b <;> simp only [Fin.ext_iff] at eq
  · exact comparable M rd a b r
  · omega
  · omega
  · exact proper y z ⟨hy,a⟩ ⟨hz,b⟩ r (by omega)

/-- No three independent sets can cover the complement of a point
if one contains a whole signed neighbourhood of that point. -/
theorem signCover {A B C : X → Prop} {x} (rd : Red d)
    (a : Independent M A) (b : Independent M B) (c : Independent M C)
    (sub : ∀ y, M.L x y = d → A y) (cov : ∀ y, y ≠ x → A y ∨ B y ∨ C y) : False := by
  classical
  apply deleteSign M x rd
  refine ⟨fun y ↦ if B y then 1 else 0,fun y z hy hz r eq ↦ ?_⟩
  have choose (u) (hu : u ≠ x ∧ M.L x u ≠ d) : B u ∨ C u :=
    (cov u hu.1).resolve_left fun e ↦ hu.2 ((fullSign M rd a sub u).mp e)
  dsimp only at eq
  split_ifs at eq with by' bz bz
  · exact b _ _ by' bz r
  · contradiction
  · contradiction
  · exact c _ _ ((choose y hy).resolve_left by') ((choose z hz).resolve_left bz) r

/-- Every class of a proper four-colouring has at least two other
classes reachable in each fixed red direction. -/
theorem fourTargets [Nonempty X] (k : X → Fin 4)
    (proper : ∀ x y, Red (M.L x y) → k x ≠ k y) (i j : Fin 4) (rd : Red d) :
    ∃ x y, k x = i ∧ k y ≠ j ∧ M.L x y = d := by
  classical
  have cls (a : Fin 4) : Independent M (fun x ↦ k x = a) :=
    fun x y hx hy r ↦ proper x y r (hx.trans hy.symm)
  have full : ∃ x, k x = i := by
    by_contra! miss
    let f (a : Fin 4) : Fin 3 := if _ : a < i then ⟨a.val,by omega⟩ else ⟨a.val-1,by omega⟩
    apply noProperThree M (f ∘ k)
    intro x y r e
    have := miss x
    have := miss y
    apply proper x y r
    simp only [Function.comp_apply,f] at e
    split_ifs at e <;> simp only [Fin.ext_iff] at e <;> omega
  obtain ⟨x,hx⟩ := full
  by_contra! no
  have sub (u) (hu : k u = i) (v) (e : M.L u v = d) : k v = j :=
    of_not_not fun n ↦ no u v hu n e
  obtain ⟨y,xy,_⟩ := extreme M rd (.inl rfl) x ∅
  have ij : i ≠ j := fun e ↦ proper x y (xy.symm ▸ rd)
    (hx.trans (e.trans (sub x hx y xy).symm))
  obtain ⟨s,t,p⟩ := (show ∀ i j : Fin 4, i ≠ j → ∃ s t, ∀ u : Fin 4,
    u = i ∨ u = j ∨ u = s ∨ u = t by decide) i j ij
  apply signCover M rd (cls j) (cls s) (cls t) (sub x hx)
  intro u ne
  have blk : Block M (fun z ↦ k z = j) :=
    fun z hz ↦ ⟨d,rd,fun w hw e ↦ cls j z w hz hw (e.symm ▸ rd)⟩
  exact (p (k u)).resolve_left fun hu ↦ ne (confinedCentre M blk rd rd (sub u hu) (sub x hx))

theorem completeIndex (D : Fin 4 → Fin 4 → Prop)
    (left : ∀ i j t, D i j → D i t → j = t)
    (right : ∀ i j s, D i j → D s j → i = s)
    (meet : ∀ i j s t, D i j → D s t → i = s ∨ i = t ∨ j = s ∨ j = t) :
    ∃ c, ∀ i, ¬ D c i ∧ ¬ D i c := by
  have free : ∀ i j s : Fin 4, ∃ c, c ≠ i ∧ c ≠ j ∧ c ≠ s := by decide
  by_cases two : ∃ i j k, D i j ∧ D j k ∧ i ≠ k
  · obtain ⟨i,j,k,a,b,ne⟩ := two
    obtain ⟨c,ci,cj,ck⟩ := free i j k
    refine ⟨c,fun t ↦ ⟨fun h ↦ ?_,fun h ↦ ?_⟩⟩
    · have u := meet i j c t a h
      have v := meet j k c t b h
      have n : j ≠ t := fun e ↦ ci (right c t i h (e ▸ a))
      grind
    · have u := meet i j t c a h
      have v := meet j k t c b h
      have n : j ≠ t := fun e ↦ ck (left t c k h (e ▸ b))
      grind
  by_cases one : ∃ i j, D i j
  · obtain ⟨i,j,a⟩ := one
    obtain ⟨c,ci,cj,_⟩ := free i j i
    refine ⟨c,fun t ↦ ⟨fun h ↦ ?_,fun h ↦ ?_⟩⟩
    · have n : t ≠ j := fun e ↦ ci (right c t i h (e.symm ▸ a))
      have u : t ≠ i := fun e ↦ two ⟨c,i,j,e ▸ h,a,cj⟩
      have := meet i j c t a h
      grind
    · have n : t ≠ i := fun e ↦ cj (left t c j h (e.symm ▸ a))
      have u : t ≠ j := fun e ↦ two ⟨i,j,c,a,e ▸ h,ci.symm⟩
      have := meet i j t c a h
      grind
  exact ⟨0,fun i ↦ ⟨fun h ↦ one ⟨_,_,h⟩,fun h ↦ one ⟨_,_,h⟩⟩⟩

/-- A class joined to each of the other three in both red directions.
The witnessing endpoints can depend on the class and direction. -/
theorem fourHub [Nonempty X] (k : X → Fin 4)
    (proper : ∀ x y, Red (M.L x y) → k x ≠ k y) :
    ∃ c, ∀ i, i ≠ c → Arrow M k c i 1 ∧ Arrow M k i c 1 := by
  let D (i j) := i ≠ j ∧ ¬ Arrow M k i j 1
  have fourth : ∀ i j t : Fin 4, i ≠ j → i ≠ t → j ≠ t →
      ∃ s, ∀ a, a ≠ i → a ≠ s → a = j ∨ a = t := by decide
  have left (i j t) (a : D i j) (b : D i t) : j = t := by
    by_contra n
    obtain ⟨s,rule⟩ := fourth i j t a.1 b.1 n
    obtain ⟨x,y,hx,hy,e⟩ := fourTargets M k proper i s (.inl rfl)
    have ne : k y ≠ i := fun t ↦ proper x y (.inl e) (hx.trans t.symm)
    rcases rule _ ne hy with p | p
    · exact a.2 ⟨_,_,hx,p,e⟩
    · exact b.2 ⟨_,_,hx,p,e⟩
  have right (i j t) (a : D i j) (b : D t j) : i = t := by
    by_contra n
    obtain ⟨s,rule⟩ := fourth j i t a.1.symm b.1.symm n
    obtain ⟨x,y,hx,hy,e⟩ := fourTargets M k proper j s (.inr rfl)
    have ne : k y ≠ j := fun t ↦ proper x y (.inr e) (hx.trans t.symm)
    have rev : M.L y x = 1 := by rw [M.L_conv sound.lawful x y,e]; rfl
    rcases rule _ ne hy with p | p
    · exact a.2 ⟨_,_,p,hx,rev⟩
    · exact b.2 ⟨_,_,p,hx,rev⟩
  have meet (i j s t) (a : D i j) (b : D s t) : i = s ∨ i = t ∨ j = s ∨ j = t := by
    by_contra! n
    have all : ∀ i j s t : Fin 4, i ≠ j → s ≠ t → i ≠ s → i ≠ t → j ≠ s → j ≠ t →
        ∀ v, v = i ∨ v = j ∨ v = s ∨ v = t := by decide
    have cls (u) : Independent M (fun x ↦ k x = u) :=
      fun _ _ hx hy r ↦ proper _ _ r (hx.trans hy.symm)
    exact noPairing M ∅ (fun x _ ↦ all i j s t a.1 b.1 n.1 n.2.1 n.2.2.1 n.2.2.2 (k x))
      (cls i) (cls j) (cls s) (cls t) (.inl rfl) (.inl rfl)
      (fun _ _ hx hy e ↦ a.2 ⟨_,_,hx,hy,e⟩) (fun _ _ hx hy e ↦ b.2 ⟨_,_,hx,hy,e⟩)
  obtain ⟨c,h⟩ := completeIndex D left right meet
  exact ⟨c,fun i n ↦ ⟨of_not_not fun e ↦ (h i).1 ⟨n.symm,e⟩,
    of_not_not fun e ↦ (h i).2 ⟨n,e⟩⟩⟩

end RACatalog.S0N2.RA79
