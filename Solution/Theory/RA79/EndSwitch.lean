/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Nesting
public import Solution.Theory.RA79.Deletion

/-! # A seven-role obstruction to alignment at an extreme

Use two staggered pairs of an aligned half-graph in each row.
The red pair u,v has a reverse blue midpoint m. For the blue pair x,y
take the red path x → l → y and a blue path y < z < l.
The high points v and y are extreme over previous rows.

After thinning, each strict cross label depends only on the two roles.
The table below shows that some asymmetric red interaction must have
a blue direction opposite to at least one of its chains. All finite
inferences use kernel reduction on individual relations on five labels.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndSwitch
open Deletion
variable {X : Type*}

/-- The two pairs and the three witnesses in a single row. -/
def Row (M : code.Rep X) (a b : ℕ) (x y l u m v z : X) :=
  M.L x y = b ∧ M.L x l = a ∧ M.L l y = a ∧ M.L y z = b ∧ M.L z l = b ∧
  M.L u v = a ∧ M.L v m = b ∧ M.L m u = b ∧ M.L u x = b ∧ M.L v y = b ∧
  M.L u y = a ∧ M.L x v = b

/-- Fixed interactions between the original roles x,y,u,v at indices 0,1,3,5. -/
def Cross (d : Fin 7 → Fin 7 → ℕ) (a b : ℕ) :=
  d 0 0 = b ∧ d 1 1 = b ∧ d 0 1 = a ∧ d 1 0 = 7 - b ∧
  d 3 3 = b ∧ d 5 5 = b ∧ d 3 0 = b ∧ d 0 3 = b ∧
  d 5 1 = b ∧ d 1 5 = b ∧ d 3 1 = a ∧ d 0 5 = a ∧
  d 5 0 = 7 - b ∧ d 1 3 = 7 - b ∧ d 3 5 = a ∧ d 5 3 = 7 - b

private abbrev V := Fin 5

/-- Normalize the two signs independently, keeping the identity label. -/
private def paint (a b x : ℕ) : V :=
  if x = 0 then 0 else if x = a then 1 else if x = 3 - a then 2 else if x = b then 3 else 4

private abbrev tri (x y z : V) : Prop := code.cyc x y z = true

private abbrev matchDir (x y p q : V) : Prop :=
  (x = 1 ∨ x = 2) → (y = 3 ∨ y = 4) → (p = 3 ∨ p = 4) → (q = 3 ∨ q = 4) →
    p.val = 7 - y.val ∧ q.val = 7 - y.val


set_option maxHeartbeats 4000000 in
-- Normalizing the four possible pairs of signs checks six finite variables.
set_option synthInstance.maxSize 20000 in
private theorem direction {a b x y p q : ℕ} (r : Red a) (k : Blue b)
    (hx : x < 5) (hy : y < 5) (hp : p < 5) (hq : q < 5)
    (h : Red x → Blue y → Blue p → Blue q → p = 7 - y ∧ q = 7 - y) :
    matchDir (paint a b x) (paint a b y) (paint a b p) (paint a b q) := by
  have check : ∀ a b : Fin 5, Red a → Blue b → ∀ x y p q : Fin 5, (Red x → Blue y → Blue p →
   Blue q →
      p.val = 7 - y.val ∧ q.val = 7 - y.val) →
      matchDir (paint a b x) (paint a b y) (paint a b p) (paint a b q) := by
    unfold Red Blue matchDir
    decide
  exact check ⟨a,by unfold Red at r; omega⟩ ⟨b,by unfold Blue at k; omega⟩ r k
    ⟨x,hx⟩ ⟨y,hy⟩ ⟨p,hp⟩ ⟨q,hq⟩ h

set_option maxHeartbeats 4000000 in
-- Triangle normalization checks five finite variables.
set_option synthInstance.maxSize 20000 in
private theorem triangle {a b : ℕ} (r : Red a) (k : Blue b) (M : code.Rep X) (x y z : X) :
    tri (paint a b (M.L x y)) (paint a b (M.L y z)) (paint a b (M.L x z)) := by
  have check : ∀ a b : Fin 5, Red a → Blue b → ∀ x y z : Fin 5, code.cyc x y z = true →
      tri (paint a b x) (paint a b y) (paint a b z) := by
    unfold Red Blue tri
    decide
  exact check ⟨a,by unfold Red at r; omega⟩ ⟨b,by unfold Blue at k; omega⟩ r k
    ⟨_,M.lt x y⟩ ⟨_,M.lt y z⟩ ⟨_,M.lt x z⟩ (M.cyc x z y)

private theorem highDir {x a b : ℕ} (r : Red a) (k : Blue b) (hx : x < 5) (h : x ≠ 7 - b) :
    paint a b x ≠ 4 := by
  rcases r with rfl|rfl <;> rcases k with rfl|rfl <;> unfold paint <;> split_ifs <;>
    first | decide | omega

set_option maxHeartbeats 4000000 in
-- Propagation through all branches requires repeated finite decisions.
set_option synthInstance.maxSize 20000 in
set_option maxRecDepth 4096 in
/-- The table uses one variable for each of the unfixed strict cross labels.
The constraints below are triangles among three successive rows, followed
by the alignment rule and the high-end tests. Variables such as ly denote
the normalized label from an earlier l to a later y. The proof narrows
the possible labels, branching only on ll and ml. -/
private theorem obstruction (ly xl lv lz xz ul zx mx my ml zl yz yl ym zy zz ll lm lu vl mv mm : V)
    (h0 : tri 1 ly 1)
    (h1 : tri xl 1 1)
    (h2 : tri 1 lv 1)
    (h3 : tri 1 lz xz)
    (h4 : tri 3 xl ul)
    (h5 : tri xz 3 xl)
    (h6 : tri 3 zx 4)
    (h7 : tri mx 3 my)
    (h8 : tri mx 1 ml)
    (h9 : tri zx 1 zl)
    (h10 : tri 3 3 mx)
    (h11 : tri 3 mx 4)
    (h12 : tri 3 3 yz)
    (h13 : tri 1 3 lv)
    (h14 : tri 1 yz lz)
    (h15 : tri 3 zl yl)
    (h16 : tri yz 3 yl)
    (h17 : tri ym 3 4)
    (h18 : tri 3 3 ym)
    (h19 : tri ly 3 lz)
    (h20 : tri ul 1 1)
    (h21 : tri ml 1 my)
    (h22 : tri zl 1 zy)
    (h23 : tri zy 3 zz)
    (h24 : tri 3 ll zl)
    (h25 : tri lz 3 ll)
    (h26 : tri lm 3 lu)
    (h27 : tri lv 3 lm)
    (h28 : tri 3 ul ml)
    (h29 : tri 3 ml vl)
    (h30 : tri mv 3 mm)
    (h31 : tri xz zx 3)
    (h32 : tri 4 ul yl)
    (h33 : tri 3 vl yl)
    (h34 : tri yz zz yz)
    (h35 : tri zy 3 zy)
    (h36 : tri ly yl ll)
    (h37 : tri ll ll ll)
    (h38 : tri vl lu 4)
    (h39 : tri mm mm mm)
    (h40 : matchDir yl ly 3 ll)
    (h41 : matchDir ym my 3 mm)
    (h42 : matchDir yz zy 3 zz)
    (h43 : matchDir lu ul ll 3)
    (h44 : matchDir lm ml ll mm)
    (h45 : matchDir vl lv 3 ll)
    (h46 : matchDir lz zl ll zz)
    (h47 : matchDir zl lz zz ll)
    (h48 : ly ≠ 4)
    (h49 : lv ≠ 4)
    (h50 : my ≠ 4)
    (h51 : zy ≠ 4)
    (h52 : mv ≠ 4) : False := by
  have t0 := (show ∀ ly : V, tri 1 ly 1 → (ly = 0 ∨ ly = 3 ∨ ly = 4) by decide) ly h0
  have t1 := (show ∀ xl : V, tri xl 1 1 → (xl = 0 ∨ xl = 3 ∨ xl = 4) by decide) xl h1
  have t2 := (show ∀ lv : V, tri 1 lv 1 → (lv = 0 ∨ lv = 3 ∨ lv = 4) by decide) lv h2
  have t3 := (show ∀ zx : V, tri 3 zx 4 → (zx = 1 ∨ zx = 2 ∨ zx = 4) by decide) zx h6
  have t4 := (show ∀ mx : V, tri 3 3 mx → (mx = 1 ∨ mx = 2 ∨ mx = 3) by decide) mx h10
  have t5 := (show ∀ mx : V, tri 3 mx 4 →
      (mx = 1 ∨ mx = 2 ∨ mx = 3) → (mx = 1 ∨ mx = 2) by decide) mx h11 t4
  have t6 := (show ∀ yz : V, tri 3 3 yz → (yz = 1 ∨ yz = 2 ∨ yz = 3) by decide) yz h12
  have t7 := (show ∀ lv : V, tri 1 3 lv →
      (lv = 0 ∨ lv = 3 ∨ lv = 4) → (lv = 3 ∨ lv = 4) by decide) lv h13 t2
  have t8 := (show ∀ ym : V, tri ym 3 4 → (ym = 1 ∨ ym = 2 ∨ ym = 4) by decide) ym h17
  have t9 := (show ∀ ym : V, tri 3 3 ym →
      (ym = 1 ∨ ym = 2 ∨ ym = 4) → (ym = 1 ∨ ym = 2) by decide) ym h18 t8
  have t10 := (show ∀ ul : V, tri ul 1 1 → (ul = 0 ∨ ul = 3 ∨ ul = 4) by decide) ul h20
  have t11 := (show ∀ xz zx : V, tri xz zx 3 →
      (zx = 1 ∨ zx = 2 ∨ zx = 4) → (xz = 1 ∨ xz = 2 ∨ xz = 3 ∨ xz = 4) by decide) xz zx h31 t3
  have t12 := (show ∀ zy : V, tri zy 3 zy → (zy = 1 ∨ zy = 2 ∨ zy = 3 ∨ zy = 4) by decide) zy h35
  have t13 := (show ∀ ll : V, tri ll ll ll → (ll = 0 ∨ ll = 3 ∨ ll = 4) by decide) ll h37
  have t14 := (show ∀ mm : V, tri mm mm mm → (mm = 0 ∨ mm = 3 ∨ mm = 4) by decide) mm h39
  have t15 := (show ∀ ly : V, ly ≠ 4 →
      (ly = 0 ∨ ly = 3 ∨ ly = 4) → (ly = 0 ∨ ly = 3) by decide) ly h48 t0
  have t16 := (show ∀ lv : V, lv ≠ 4 → (lv = 3 ∨ lv = 4) → (lv = 3) by decide) lv h49 t7
  have t17 := (show ∀ my : V, my ≠ 4 → (my = 0 ∨ my = 1 ∨ my = 2 ∨ my = 3) by decide) my h50
  have t18 := (show ∀ zy : V, zy ≠ 4 →
      (zy = 1 ∨ zy = 2 ∨ zy = 3 ∨ zy = 4) → (zy = 1 ∨ zy = 2 ∨ zy = 3) by decide) zy h51 t12
  have t19 := (show ∀ mv : V, mv ≠ 4 → (mv = 0 ∨ mv = 1 ∨ mv = 2 ∨ mv = 3) by decide) mv h52
  have t20 := (show ∀ mx my : V, tri mx 3 my →
      (mx = 1 ∨ mx = 2) → (my = 0 ∨ my = 1 ∨ my = 2 ∨ my = 3) → (my = 1 ∨ my = 2 ∨ my = 3) by
        decide) mx my h7 t5 t17
  have t21 := (show ∀ mx ml : V, tri mx 1 ml →
      (mx = 1 ∨ mx = 2) → (ml = 0 ∨ ml = 2 ∨ ml = 3 ∨ ml = 4) by decide) mx ml h8 t5
  have t22 := (show ∀ ly lz : V, tri ly 3 lz →
      (ly = 0 ∨ ly = 3) → (lz = 1 ∨ lz = 2 ∨ lz = 3) by decide) ly lz h19 t15
  have t23 := (show ∀ zy zz : V, tri zy 3 zz →
      (zy = 1 ∨ zy = 2 ∨ zy = 3) → (zz = 1 ∨ zz = 2 ∨ zz = 3 ∨ zz = 4) by decide) zy zz h23 t18
  have t24 := (show ∀ lz ll : V, tri lz 3 ll →
      (lz = 1 ∨ lz = 2 ∨ lz = 3) → (ll = 0 ∨ ll = 3 ∨ ll = 4) → (ll = 3 ∨ ll = 4) by
        decide) lz ll h25 t22 t13
  have t25 := (show ∀ lv lm : V, tri lv 3 lm →
      (lv = 3) → (lm = 1 ∨ lm = 2 ∨ lm = 3) by decide) lv lm h27 t16
  have t26 := (show ∀ mv mm : V, tri mv 3 mm →
      (mv = 0 ∨ mv = 1 ∨ mv = 2 ∨ mv = 3) → (mm = 0 ∨ mm = 3 ∨ mm = 4) → (mm = 3 ∨ mm = 4) by
        decide) mv mm h30 t19 t14
  have t27 := (show ∀ ym my mm : V, matchDir ym my 3 mm →
      (ym = 1 ∨ ym = 2) → (my = 1 ∨ my = 2 ∨ my = 3) → (mm = 3 ∨ mm = 4) → (my = 1 ∨ my = 2) by
        decide) ym my mm h41 t9 t20 t26
  have t28 := (show ∀ vl lv ll : V, matchDir vl lv 3 ll →
      (lv = 3) → (ll = 3 ∨ ll = 4) → (vl = 0 ∨ vl = 3 ∨ vl = 4) by decide) vl lv ll h45 t16 t24
  have t29 := (show ∀ ml my : V, tri ml 1 my →
      (ml = 0 ∨ ml = 2 ∨ ml = 3 ∨ ml = 4) → (my = 1 ∨ my = 2) → (ml = 0 ∨ ml = 3 ∨ ml = 4) by
        decide) ml my h21 t21 t27
  rcases t24 with hll3 | hll4
  · have t30 := (show ∀ ll zl : V, tri 3 ll zl →
      (ll = 3) → (zl = 1 ∨ zl = 2 ∨ zl = 3) by decide) ll zl h24 hll3
    rcases t29 with hml0 | hml3 | hml4
    · have t31 := (show ∀ ul ml : V, tri 3 ul ml → (ml = 0) → (ul = 4) by decide) ul ml h28 hml0
      have t32 := (show ∀ ml vl : V, tri 3 ml vl → (ml = 0) → (vl = 3) by decide) ml vl h29 hml0
      have t33 := (show ∀ ul yl : V, tri 4 ul yl →
          (ul = 4) → (yl = 1 ∨ yl = 2 ∨ yl = 4) by decide) ul yl h32 t31
      have t34 := (show ∀ vl yl : V, tri 3 vl yl →
          (vl = 3) → (yl = 1 ∨ yl = 2 ∨ yl = 4) → (yl = 1 ∨ yl = 2) by decide) vl yl h33 t32 t33
      have t35 := (show ∀ ly yl ll : V, tri ly yl ll →
          (ly = 0 ∨ ly = 3) → (yl = 1 ∨ yl = 2) → (ll = 3) → (ly = 3) by
            decide) ly yl ll h36 t15 t34 hll3
      exact (show ∀ yl ly ll : V, matchDir yl ly 3 ll →
          (yl = 1 ∨ yl = 2) → (ly = 3) → (ll = 3) → False by decide) yl ly ll h40 t34 t35 hll3
    · have t36 := (show ∀ ml vl : V, tri 3 ml vl →
        (ml = 3) → (vl = 0 ∨ vl = 3 ∨ vl = 4) → (vl = 3) by decide) ml vl h29 hml3 t28
      have t37 := (show ∀ vl yl : V, tri 3 vl yl →
          (vl = 3) → (yl = 1 ∨ yl = 2 ∨ yl = 3) by decide) vl yl h33 t36
      have t38 := (show ∀ vl lu : V, tri vl lu 4 →
          (vl = 3) → (lu = 1 ∨ lu = 2 ∨ lu = 4) by decide) vl lu h38 t36
      have t39 := (show ∀ lm ml ll mm : V, matchDir lm ml ll mm →
          (lm = 1 ∨ lm = 2 ∨ lm = 3) → (ml = 3) → (ll = 3) → (mm = 3 ∨ mm = 4) → (lm = 3) by
            decide) lm ml ll mm h44 t25 hml3 hll3 t26
      have t40 := (show ∀ lm lu : V, tri lm 3 lu →
          (lm = 3) → (lu = 1 ∨ lu = 2 ∨ lu = 4) → (lu = 1 ∨ lu = 2) by decide) lm lu h26 t39 t38
      have t41 := (show ∀ ul yl : V, tri 4 ul yl →
          (ul = 0 ∨ ul = 3 ∨ ul = 4) → (yl = 1 ∨ yl = 2 ∨ yl = 3) → (ul = 3 ∨ ul = 4) by
            decide) ul yl h32 t10 t37
      have t42 := (show ∀ lu ul ll : V, matchDir lu ul ll 3 →
          (lu = 1 ∨ lu = 2) → (ul = 3 ∨ ul = 4) → (ll = 3) → (ul = 4) by
            decide) lu ul ll h43 t40 t41 hll3
      have t43 := (show ∀ ul yl : V, tri 4 ul yl →
          (ul = 4) → (yl = 1 ∨ yl = 2 ∨ yl = 3) → (yl = 1 ∨ yl = 2) by decide) ul yl h32 t42 t37
      have t44 := (show ∀ ly yl ll : V, tri ly yl ll →
          (ly = 0 ∨ ly = 3) → (yl = 1 ∨ yl = 2) → (ll = 3) → (ly = 3) by
            decide) ly yl ll h36 t15 t43 hll3
      exact (show ∀ yl ly ll : V, matchDir yl ly 3 ll →
          (yl = 1 ∨ yl = 2) → (ly = 3) → (ll = 3) → False by decide) yl ly ll h40 t43 t44 hll3
    · have t45 := (show ∀ ul ml : V, tri 3 ul ml →
        (ul = 0 ∨ ul = 3 ∨ ul = 4) → (ml = 4) → (ul = 4) by decide) ul ml h28 t10 hml4
      have t46 := (show ∀ ul yl : V, tri 4 ul yl →
          (ul = 4) → (yl = 1 ∨ yl = 2 ∨ yl = 4) by decide) ul yl h32 t45
      have t47 := (show ∀ ly yl ll : V, tri ly yl ll →
          (ly = 0 ∨ ly = 3) → (yl = 1 ∨ yl = 2 ∨ yl = 4) → (ll = 3) → (ly = 3) by
            decide) ly yl ll h36 t15 t46 hll3
      have t48 := (show ∀ yl ly ll : V, matchDir yl ly 3 ll →
          (yl = 1 ∨ yl = 2 ∨ yl = 4) → (ly = 3) → (ll = 3) → (yl = 4) by
            decide) yl ly ll h40 t46 t47 hll3
      have t49 := (show ∀ xl ul : V, tri 3 xl ul →
          (xl = 0 ∨ xl = 3 ∨ xl = 4) → (ul = 4) → (xl = 4) by decide) xl ul h4 t1 t45
      have t50 := (show ∀ xz xl : V, tri xz 3 xl →
          (xl = 4) → (xz = 1 ∨ xz = 2 ∨ xz = 4) by decide) xz xl h5 t49
      have t51 := (show ∀ zl yl : V, tri 3 zl yl →
          (zl = 1 ∨ zl = 2 ∨ zl = 3) → (yl = 4) → (zl = 1 ∨ zl = 2) by decide) zl yl h15 t30 t48
      have t52 := (show ∀ yz yl : V, tri yz 3 yl →
          (yz = 1 ∨ yz = 2 ∨ yz = 3) → (yl = 4) → (yz = 1 ∨ yz = 2) by decide) yz yl h16 t6 t48
      have t53 := (show ∀ zl zy : V, tri zl 1 zy →
          (zl = 1 ∨ zl = 2) → (zy = 1 ∨ zy = 2 ∨ zy = 3) → (zy = 2 ∨ zy = 3) by
            decide) zl zy h22 t51 t18
      have t54 := (show ∀ yz zz : V, tri yz zz yz →
          (yz = 1 ∨ yz = 2) → (zz = 1 ∨ zz = 2 ∨ zz = 3 ∨ zz = 4) → (zz = 3 ∨ zz = 4) by
            decide) yz zz h34 t52 t23
      have t55 := (show ∀ yz zy zz : V, matchDir yz zy 3 zz →
          (yz = 1 ∨ yz = 2) → (zy = 2 ∨ zy = 3) → (zz = 3 ∨ zz = 4) → (zy = 2) by
            decide) yz zy zz h42 t52 t53 t54
      have t56 := (show ∀ zl lz zz ll : V, matchDir zl lz zz ll →
          (zl = 1 ∨ zl = 2) → (lz = 1 ∨ lz = 2 ∨ lz = 3) → (zz = 3 ∨ zz = 4) → (ll = 3) →
           (lz = 1 ∨ lz = 2) by
            decide) zl lz zz ll h47 t51 t22 t54 hll3
      have t57 := (show ∀ lz xz : V, tri 1 lz xz →
          (lz = 1 ∨ lz = 2) → (xz = 1 ∨ xz = 2 ∨ xz = 4) → (xz = 2 ∨ xz = 4) by
            decide) lz xz h3 t56 t50
      have t58 := (show ∀ zx zl : V, tri zx 1 zl →
          (zx = 1 ∨ zx = 2 ∨ zx = 4) → (zl = 1 ∨ zl = 2) → (zx = 1 ∨ zx = 4) by
            decide) zx zl h9 t3 t51
      have t59 := (show ∀ yz lz : V, tri 1 yz lz →
          (yz = 1 ∨ yz = 2) → (lz = 1 ∨ lz = 2) → (yz = 1) by decide) yz lz h14 t52 t56
      have t60 := (show ∀ yz lz : V, tri 1 yz lz →
          (yz = 1) → (lz = 1 ∨ lz = 2) → (lz = 2) by decide) yz lz h14 t59 t56
      have t61 := (show ∀ zl zy : V, tri zl 1 zy →
          (zl = 1 ∨ zl = 2) → (zy = 2) → (zl = 1) by decide) zl zy h22 t51 t55
      have t62 := (show ∀ lz xz : V, tri 1 lz xz →
          (lz = 2) → (xz = 2 ∨ xz = 4) → (xz = 4) by decide) lz xz h3 t60 t57
      have t63 := (show ∀ zx zl : V, tri zx 1 zl →
          (zx = 1 ∨ zx = 4) → (zl = 1) → (zx = 4) by decide) zx zl h9 t58 t61
      exact (show ∀ xz zx : V, tri xz zx 3 → (xz = 4) → (zx = 4) → False by decide)
        xz zx h31 t62 t63
  · have t64 := (show ∀ lz ll : V, tri lz 3 ll →
      (lz = 1 ∨ lz = 2 ∨ lz = 3) → (ll = 4) → (lz = 1 ∨ lz = 2) by decide) lz ll h25 t22 hll4
    have t65 := (show ∀ ly yl ll : V, tri ly yl ll →
        (ly = 0 ∨ ly = 3) → (ll = 4) → (yl = 1 ∨ yl = 2 ∨ yl = 4) by decide) ly yl ll h36 t15 hll4
    have t66 := (show ∀ lz xz : V, tri 1 lz xz →
        (lz = 1 ∨ lz = 2) → (xz = 1 ∨ xz = 2 ∨ xz = 3 ∨ xz = 4) → (xz = 2 ∨ xz = 3 ∨ xz = 4) by
          decide) lz xz h3 t64 t11
    have t67 := (show ∀ yz lz : V, tri 1 yz lz →
        (yz = 1 ∨ yz = 2 ∨ yz = 3) → (lz = 1 ∨ lz = 2) → (yz = 1 ∨ yz = 3) by decide)
        yz lz h14 t6 t64
    have t68 := (show ∀ ly lz : V, tri ly 3 lz →
        (ly = 0 ∨ ly = 3) → (lz = 1 ∨ lz = 2) → (ly = 3) by decide) ly lz h19 t15 t64
    have t69 := (show ∀ vl yl : V, tri 3 vl yl →
        (vl = 0 ∨ vl = 3 ∨ vl = 4) → (yl = 1 ∨ yl = 2 ∨ yl = 4) → (vl = 3 ∨ vl = 4) by
          decide) vl yl h33 t28 t65
    have t70 := (show ∀ yl ly ll : V, matchDir yl ly 3 ll →
        (yl = 1 ∨ yl = 2 ∨ yl = 4) → (ly = 3) → (ll = 4) → (yl = 4) by
          decide) yl ly ll h40 t65 t68 hll4
    have t71 := (show ∀ zl yl : V, tri 3 zl yl →
        (yl = 4) → (zl = 1 ∨ zl = 2 ∨ zl = 4) by decide) zl yl h15 t70
    have t72 := (show ∀ yz yl : V, tri yz 3 yl →
        (yz = 1 ∨ yz = 3) → (yl = 4) → (yz = 1) by decide) yz yl h16 t67 t70
    have t73 := (show ∀ vl yl : V, tri 3 vl yl →
        (vl = 3 ∨ vl = 4) → (yl = 4) → (vl = 4) by decide) vl yl h33 t69 t70
    have t74 := (show ∀ yz zz : V, tri yz zz yz →
        (yz = 1) → (zz = 1 ∨ zz = 2 ∨ zz = 3 ∨ zz = 4) → (zz = 3 ∨ zz = 4) by
          decide) yz zz h34 t72 t23
    have t75 := (show ∀ yz zy zz : V, matchDir yz zy 3 zz →
        (yz = 1) → (zy = 1 ∨ zy = 2 ∨ zy = 3) → (zz = 3 ∨ zz = 4) → (zy = 1 ∨ zy = 2) by
          decide) yz zy zz h42 t72 t18 t74
    have t76 := (show ∀ lz zl ll zz : V, matchDir lz zl ll zz →
        (lz = 1 ∨ lz = 2) → (zl = 1 ∨ zl = 2 ∨ zl = 4) → (ll = 4) → (zz = 3 ∨ zz = 4) →
         (zl = 1 ∨ zl = 2) by
          decide) lz zl ll zz h46 t64 t71 hll4 t74
    have t77 := (show ∀ zx zl : V, tri zx 1 zl →
        (zx = 1 ∨ zx = 2 ∨ zx = 4) → (zl = 1 ∨ zl = 2) → (zx = 1 ∨ zx = 4) by decide)
        zx zl h9 t3 t76
    have t78 := (show ∀ yz lz : V, tri 1 yz lz →
        (yz = 1) → (lz = 1 ∨ lz = 2) → (lz = 2) by decide) yz lz h14 t72 t64
    have t79 := (show ∀ zl zy : V, tri zl 1 zy →
        (zl = 1 ∨ zl = 2) → (zy = 1 ∨ zy = 2) → (zl = 1) by decide) zl zy h22 t76 t75
    have t80 := (show ∀ ml vl : V, tri 3 ml vl →
        (ml = 0 ∨ ml = 3 ∨ ml = 4) → (vl = 4) → (ml = 4) by decide) ml vl h29 t29 t73
    have t81 := (show ∀ lz xz : V, tri 1 lz xz →
        (lz = 2) → (xz = 2 ∨ xz = 3 ∨ xz = 4) → (xz = 3 ∨ xz = 4) by decide) lz xz h3 t78 t66
    have t82 := (show ∀ zx zl : V, tri zx 1 zl →
        (zx = 1 ∨ zx = 4) → (zl = 1) → (zx = 4) by decide) zx zl h9 t77 t79
    have t83 := (show ∀ ul ml : V, tri 3 ul ml →
        (ul = 0 ∨ ul = 3 ∨ ul = 4) → (ml = 4) → (ul = 4) by decide) ul ml h28 t10 t80
    have t84 := (show ∀ xz zx : V, tri xz zx 3 →
        (xz = 3 ∨ xz = 4) → (zx = 4) → (xz = 3) by decide) xz zx h31 t81 t82
    have t85 := (show ∀ xl ul : V, tri 3 xl ul →
        (xl = 0 ∨ xl = 3 ∨ xl = 4) → (ul = 4) → (xl = 4) by decide) xl ul h4 t1 t83
    exact (show ∀ xz xl : V, tri xz 3 xl → (xz = 3) → (xl = 4) → False by decide) xz xl h5 t84 t85

set_option maxHeartbeats 4000000 in
-- Verify each triangle used by the finite table against the actual rows.
set_option synthInstance.maxSize 20000 in
/-- A homogeneous table of these rows cannot have every asymmetric pair aligned. -/
theorem impossible (M : code.Rep X) (p : Fin 7 → ℕ → X) (d : Fin 7 → Fin 7 → ℕ) (a b : ℕ)
    (r : Red a) (k : Blue b)
    (row : ∀ i, Row M a b (p 0 i) (p 1 i) (p 2 i) (p 3 i) (p 4 i) (p 5 i) (p 6 i))
    (eq : ∀ s t i j, i < j → M.L (p s i) (p t j) = d s t)
    (cross : Cross d a b) (high : ∀ s, d s 1 ≠ 7 - b ∧ d s 5 ≠ 7 - b)
    (aligned : ∀ s t, Red (d s t) → Blue (d t s) → Blue (d s s) → Blue (d t t) →
      d s s = 7 - d t s ∧ d t t = 7 - d t s) : False := by
  have lt (i j) : d i j < 5 := by rw [← eq i j 0 1 (by decide)]; exact M.lt _ _
  have ra : paint a b a = 1 := by rcases r with rfl|rfl <;> rfl
  have kb : paint a b b = 3 := by rcases r with rfl|rfl <;> rcases k with rfl|rfl <;> rfl
  have bc : paint a b (7 - b) = 4 := by rcases r with rfl|rfl <;> rcases k with rfl|rfl <;> rfl
  obtain ⟨cxx,cyy,cxy,cyx,cuu,cvv,cux,cxu,cvy,cyv,cuy,cxv,cvx,cyu,cuv,cvu⟩ := cross
  obtain ⟨r0xy,r0xl,r0ly,r0yz,r0zl,r0uv,r0vm,r0mu,r0ux,r0vy,r0uy,r0xv⟩ := row 0
  obtain ⟨r1xy,r1xl,r1ly,r1yz,r1zl,r1uv,r1vm,r1mu,r1ux,r1vy,r1uy,r1xv⟩ := row 1
  apply obstruction
    (paint a b (d 2 1)) (paint a b (d 0 2)) (paint a b (d 2 5))
    (paint a b (d 2 6)) (paint a b (d 0 6))
    (paint a b (d 3 2)) (paint a b (d 6 0)) (paint a b (d 4 0))
    (paint a b (d 4 1)) (paint a b (d 4 2))
    (paint a b (d 6 2)) (paint a b (d 1 6)) (paint a b (d 1 2))
    (paint a b (d 1 4)) (paint a b (d 6 1))
    (paint a b (d 6 6)) (paint a b (d 2 2)) (paint a b (d 2 4))
    (paint a b (d 2 3)) (paint a b (d 5 2))
    (paint a b (d 4 5)) (paint a b (d 4 4))
  · have h := triangle r k M (p 0 0) (p 2 0) (p 1 1)
    rw [r0xl, eq 2 1 0 1 (by decide), eq 0 1 0 1 (by decide), cxy] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 0 0) (p 2 1) (p 1 1)
    rw [eq 0 2 0 1 (by decide), r1ly, eq 0 1 0 1 (by decide), cxy] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 0 0) (p 2 0) (p 5 1)
    rw [r0xl, eq 2 5 0 1 (by decide), eq 0 5 0 1 (by decide), cxv] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 0 0) (p 2 0) (p 6 1)
    rw [r0xl, eq 2 6 0 1 (by decide), eq 0 6 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 3 0) (p 0 0) (p 2 1)
    rw [r0ux, eq 0 2 0 1 (by decide), eq 3 2 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 0 0) (p 6 1) (p 2 1)
    rw [eq 0 6 0 1 (by decide), r1zl, eq 0 2 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 1 0) (p 6 0) (p 0 1)
    rw [r0yz, eq 6 0 0 1 (by decide), eq 1 0 0 1 (by decide), cyx] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 4 0) (p 0 1) (p 1 1)
    rw [eq 4 0 0 1 (by decide), r1xy, eq 4 1 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 4 0) (p 0 1) (p 2 1)
    rw [eq 4 0 0 1 (by decide), r1xl, eq 4 2 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 6 0) (p 0 1) (p 2 1)
    rw [eq 6 0 0 1 (by decide), r1xl, eq 6 2 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 4 0) (p 3 0) (p 0 1)
    rw [r0mu, eq 3 0 0 1 (by decide), cux, eq 4 0 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 5 0) (p 4 0) (p 0 1)
    rw [r0vm, eq 4 0 0 1 (by decide), eq 5 0 0 1 (by decide), cvx] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 1 0) (p 1 1) (p 6 1)
    rw [eq 1 1 0 1 (by decide), cyy, r1yz, eq 1 6 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 2 0) (p 1 0) (p 5 1)
    rw [r0ly, eq 1 5 0 1 (by decide), cyv, eq 2 5 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 2 0) (p 1 0) (p 6 1)
    rw [r0ly, eq 1 6 0 1 (by decide), eq 2 6 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 1 0) (p 6 0) (p 2 1)
    rw [r0yz, eq 6 2 0 1 (by decide), eq 1 2 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 1 0) (p 6 1) (p 2 1)
    rw [eq 1 6 0 1 (by decide), r1zl, eq 1 2 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 1 0) (p 4 1) (p 3 1)
    rw [eq 1 4 0 1 (by decide), r1mu, eq 1 3 0 1 (by decide), cyu] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 1 0) (p 5 1) (p 4 1)
    rw [eq 1 5 0 1 (by decide), cyv, r1vm, eq 1 4 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 2 0) (p 1 1) (p 6 1)
    rw [eq 2 1 0 1 (by decide), r1yz, eq 2 6 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 3 0) (p 2 1) (p 1 1)
    rw [eq 3 2 0 1 (by decide), r1ly, eq 3 1 0 1 (by decide), cuy] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 4 0) (p 2 1) (p 1 1)
    rw [eq 4 2 0 1 (by decide), r1ly, eq 4 1 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 6 0) (p 2 1) (p 1 1)
    rw [eq 6 2 0 1 (by decide), r1ly, eq 6 1 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 6 0) (p 1 1) (p 6 1)
    rw [eq 6 1 0 1 (by decide), r1yz, eq 6 6 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 6 0) (p 2 0) (p 2 1)
    rw [r0zl, eq 2 2 0 1 (by decide), eq 6 2 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 2 0) (p 6 1) (p 2 1)
    rw [eq 2 6 0 1 (by decide), r1zl, eq 2 2 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 2 0) (p 4 1) (p 3 1)
    rw [eq 2 4 0 1 (by decide), r1mu, eq 2 3 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 2 0) (p 5 1) (p 4 1)
    rw [eq 2 5 0 1 (by decide), r1vm, eq 2 4 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 4 0) (p 3 0) (p 2 1)
    rw [r0mu, eq 3 2 0 1 (by decide), eq 4 2 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 5 0) (p 4 0) (p 2 1)
    rw [r0vm, eq 4 2 0 1 (by decide), eq 5 2 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 4 0) (p 5 1) (p 4 1)
    rw [eq 4 5 0 1 (by decide), r1vm, eq 4 4 0 1 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 0 0) (p 6 1) (p 0 2)
    rw [eq 0 6 0 1 (by decide), eq 6 0 1 2 (by decide), eq 0 0 0 2 (by decide), cxx] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 1 0) (p 3 1) (p 2 2)
    rw [eq 1 3 0 1 (by decide), cyu, eq 3 2 1 2 (by decide), eq 1 2 0 2 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 1 0) (p 5 1) (p 2 2)
    rw [eq 1 5 0 1 (by decide), cyv, eq 5 2 1 2 (by decide), eq 1 2 0 2 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 1 0) (p 6 1) (p 6 2)
    rw [eq 1 6 0 1 (by decide), eq 6 6 1 2 (by decide), eq 1 6 0 2 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 6 0) (p 1 1) (p 1 2)
    rw [eq 6 1 0 1 (by decide), eq 1 1 1 2 (by decide), cyy, eq 6 1 0 2 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 2 0) (p 1 1) (p 2 2)
    rw [eq 2 1 0 1 (by decide), eq 1 2 1 2 (by decide), eq 2 2 0 2 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 2 0) (p 2 1) (p 2 2)
    rw [eq 2 2 0 1 (by decide), eq 2 2 1 2 (by decide), eq 2 2 0 2 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 5 0) (p 2 1) (p 3 2)
    rw [eq 5 2 0 1 (by decide), eq 2 3 1 2 (by decide), eq 5 3 0 2 (by decide), cvu] at h
    simpa only [ra, kb, bc] using h
  · have h := triangle r k M (p 4 0) (p 4 1) (p 4 2)
    rw [eq 4 4 0 1 (by decide), eq 4 4 1 2 (by decide), eq 4 4 0 2 (by decide)] at h
    simpa only [ra, kb, bc] using h
  · have h := direction r k (lt _ _) (lt _ _) (lt _ _) (lt _ _) (aligned 1 2)
    rw [cyy] at h
    simpa only [ra, kb, bc] using h
  · have h := direction r k (lt _ _) (lt _ _) (lt _ _) (lt _ _) (aligned 1 4)
    rw [cyy] at h
    simpa only [ra, kb, bc] using h
  · have h := direction r k (lt _ _) (lt _ _) (lt _ _) (lt _ _) (aligned 1 6)
    rw [cyy] at h
    simpa only [ra, kb, bc] using h
  · have h := direction r k (lt _ _) (lt _ _) (lt _ _) (lt _ _) (aligned 2 3)
    rw [cuu] at h
    simpa only [ra, kb, bc] using h
  · have h := direction r k (lt _ _) (lt _ _) (lt _ _) (lt _ _) (aligned 2 4)
    exact h
  · have h := direction r k (lt _ _) (lt _ _) (lt _ _) (lt _ _) (aligned 5 2)
    rw [cvv] at h
    simpa only [ra, kb, bc] using h
  · have h := direction r k (lt _ _) (lt _ _) (lt _ _) (lt _ _) (aligned 2 6)
    exact h
  · have h := direction r k (lt _ _) (lt _ _) (lt _ _) (lt _ _) (aligned 6 2)
    exact h
  · exact highDir r k (lt _ _) (high 2).1
  · exact highDir r k (lt _ _) (high 2).2
  · exact highDir r k (lt _ _) (high 4).1
  · exact highDir r k (lt _ _) (high 6).1
  · exact highDir r k (lt _ _) (high 4).2

end RACatalog.S0N2.RA79.EndSwitch
