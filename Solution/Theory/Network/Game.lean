/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/
module

public import Solution.Theory.Network.Table
public meta import Solution.Theory.Network.Table
public meta import Lean.Elab.Command
public import Lean.Elab.Command

/-!
# Reconstructing the network game

`network_goals` defines propositions. Each line gives the number of points and
the triangular array of edge masks (encoded by adding 64 to each mask).
`network_moves` proves each proposition conditional on its dependencies
within the batch, so these proofs can be checked in parallel. A line gives
a move ijab requesting a point z with labels a and b from points i and j,
and copies of earlier lemmas. A copy gives its lemma number, an optional
reversal of all arrows (`-` for reversal and `+` for unchanged), and the
images of its points (`a` is point 0). The next unused point denotes the
witness. Finally `network_chain` applies the conditional lemmas in order,
discharging each hypothesis by a theorem already checked by the kernel.

The elaborator constructs ordinary proof terms. It propagates the possible
labels to the witness using triangle constraints and the earlier lemmas,
then splits a remaining domain if needed. Each generated theorem has just
the edge assumptions specified by the masks. The kernel checks all proof
terms, including the maps of points and all domain reductions.
-/

public meta section
namespace RACatalog.S2N1.Network.Game

open Lean Elab Command

structure Edge where
  i : Nat
  j : Nat
  m : Nat
  deriving Inhabited

structure Spec where
  name : Name
  n : Nat
  edges : Array Edge
  deriving Inhabited

structure Fact where
  mask : Nat
  pf : Expr
  deriving Inhabited

abbrev Row := Array Fact

structure Config where
  base : Name
  rules : Expr
  images : Array (Array Nat)

structure Board where
  cfg : Config
  X : Expr
  M : Expr
  pt : Array Expr
  facts : Array Row
  n : Nat

structure Copy where
  term : Expr
  edges : Array Edge
  req : Array Nat
  deriving Inhabited

def lit := mkRawNatLit
def refl (n : Nat) := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (lit n)
def mirror (x : Nat) := (x &&& 7) ||| ((x &&& 8) <<< 1) ||| ((x &&& 16) >>> 1)

/-- The algebra-specific module provides `rules` and the literal `packed`
checked by `rules.correct`. A copy reversing the arrows also requires that
module's `Table.dual`, which need not exist for an asymmetric table. -/
def config (base : Name) : CoreM Config := do
  let name := base ++ `packed
  let some info := (← getEnv).find? name | throwError "missing table {name}"
  let some packed := info.value?.bind Expr.rawNatLit? | throwError "expected table literal"
  let images := (Array.range 32).map fun a => (Array.range 32).map fun b =>
    31 &&& (packed >>> (5 * (32 * a + b)))
  return ⟨base,mkConst (base ++ `rules),images⟩

def has (rules : Expr) (X M x y : Expr) (m : Nat) := mkAppN (mkApp (mkConst ``Table.Has) rules) #[X,M,x,y,lit m]

def fact (G : Board) (r : Row) (i j m : Nat) : Expr := Id.run do
  let u := if j == G.n then r[i]! else if i == G.n then r[j]! else G.facts[i]![j]!
  let v := if i == G.n then
      ⟨mirror u.mask, mkAppN (mkApp (mkConst ``Table.reverse) G.cfg.rules)
        #[G.X,G.M,G.pt[j]!,G.pt[i]!,lit u.mask,lit (mirror u.mask),refl (mirror u.mask),u.pf]⟩
    else u
  if m == v.mask then return v.pf
  return mkAppN (mkApp (mkConst ``Table.weaken) G.cfg.rules)
    #[G.X,G.M,G.pt[i]!,G.pt[j]!,lit v.mask,lit m,refl v.mask,v.pf]

def instanceOf (G : Board) (r : Row) (c : Copy) : Expr :=
  c.edges.foldl (fun t e => mkApp t (fact G r e.i e.j e.m)) c.term

def restrict (G : Board) (r : Row) (i m : Nat) (hyp body : Expr) : Fact := Id.run do
  let h := r[i]!
  let a := G.pt[i]!
  let b := G.pt[G.n]!
  let t := h.mask &&& (31 ^^^ m)
  let f := mkLambda `h .default (has G.cfg.rules G.X G.M a b m) (body.abstract #[hyp])
  let e := mkAppN (mkApp (mkConst ``Table.remove) G.cfg.rules)
    #[G.X,G.M,a,b,lit h.mask,lit m,lit t,refl t,h.pf,f]
  return ⟨t,e⟩

def propagate (G : Board) (r : Row) : Row := Id.run do
  let mut s := r
  for i in [:G.n] do
    let p := s[i]!
    if p.mask == 31 then continue
    for j in [:G.n] do
      let h := G.facts[i]![j]!
      if h.mask == 31 then continue
      let q := s[j]!
      let t := G.cfg.images[h.mask]![p.mask]! &&& q.mask
      if t != q.mask then
        let e := mkAppN (mkApp (mkConst ``Table.narrow) G.cfg.rules)
          #[G.X,G.M,G.pt[i]!,G.pt[j]!,G.pt[G.n]!,lit h.mask,lit p.mask,lit q.mask,lit t,
            refl t,h.pf,p.pf,q.pf]
        s := s.set! j ⟨t,e⟩
        if t == 0 then return s
  return s

/-- Prove the smaller domain once, then use it as a hypothesis in the
remaining argument. Substituting the proof at each use can make deeply
nested exclusions prohibitively large. -/
def bindRestriction (G : Board) (i : Nat) (x : Expr) (p : Fact) (e : Expr) : Expr :=
  let t := has G.cfg.rules G.X G.M G.pt[i]! G.pt[G.n]! p.mask
  let body := e.abstract #[x]
  if body.hasLooseBVars then mkApp (mkLambda `h .default t body) p.pf else e

partial def solve (G : Board) (copies : Array Copy) (r : Row) : CoreM Expr := do
  let mut s := r
  repeat
    let t := propagate G s
    for i in [:G.n] do
      if t[i]!.mask == 0 then
        return mkAppN (mkApp (mkConst ``Table.empty) G.cfg.rules) #[G.X,G.M,G.pt[i]!,G.pt[G.n]!,t[i]!.pf]
    let mut changed := false
    for i in [:G.n] do
      if t[i]!.mask != s[i]!.mask then changed := true
    s := t
    if changed then continue
    for c in copies do
      let mut u := G.n
      let mut skip := false
      for i in [:G.n] do
        let a := s[i]!.mask
        let m := c.req[i]!
        if a &&& m != a then
          if u != G.n || a &&& m == 0 then
            skip := true
            break
          u := i
      if skip then continue
      if u == G.n then return instanceOf G s c
      let f := mkFVar (← mkFreshFVarId)
      let m := c.req[u]!
      let e := instanceOf G (s.set! u ⟨m,f⟩) c
      let p := restrict G s u m f e
      let x := mkFVar (← mkFreshFVarId)
      let t ← solve G copies (s.set! u ⟨p.mask,x⟩)
      return bindRestriction G u x p t
    break
  let mut i := G.n
  let mut min := 6
  for j in [:G.n] do
    let a := s[j]!.mask
    let size := ((List.range 5).filter (a.testBit ·)).length
    if size > 1 && size < min then
      i := j
      min := size
  if i == G.n then throwError "uncovered extension in network game"
  let a := s[i]!.mask
  let m := a &&& (32-a)
  let f := mkFVar (← mkFreshFVarId)
  let e ← solve G copies (s.set! i ⟨m,f⟩)
  let p := restrict G s i m f e
  let x := mkFVar (← mkFreshFVarId)
  let t ← solve G copies (s.set! i ⟨p.mask,x⟩)
  return bindRestriction G i x p t

def signature (name : Name) (ty : Expr) : Spec := Id.run do
  let mut t := ty.bindingBody!.bindingBody!
  let mut n := 0
  while t.isForall && t.bindingDomain!.isBVar do
    n := n + 1
    t := t.bindingBody!
  let mut edges := #[]
  while t.isForall do
    let d := t.bindingDomain!
    let off := n + edges.size - 1
    let i := off - d.appFn!.appFn!.appArg!.bvarIdx!
    let j := off - d.appFn!.appArg!.bvarIdx!
    let m := d.appArg!.rawNatLit?.get!
    edges := edges.push (Edge.mk i j m)
    t := t.bindingBody!
  return ⟨name,n,edges⟩

def part (ns : Name) (k : String) (i : Nat) := ns ++ Name.mkSimple s!"{k}{i}"

def getSpec (ns : Name) (i : Nat) : CoreM Spec := do
  let name := part ns "goal" i
  let some info := (← getEnv).find? name | throwError "unknown signature {name}"
  let some ty := info.value? | throwError "expected definition {name}"
  return signature name ty

def copy (G : Board) (ns : Name) (start : Nat) (s : String) :
    CoreM (Copy × Option (Expr × Expr)) := do
  let rev := s.contains '-'
  let [num,pts] := s.splitOn (if rev then "-" else "+") | throwError "bad copy {s}"
  let some j := num.toNat? | throwError "bad reference {num}"
  let p ← getSpec ns j
  let f := mkFVar (← mkFreshFVarId)
  let prior := if j < start then mkConst (part ns "step" j) else f
  let premise := if j < start then none else some (f,mkConst p.name)
  let perm := pts.toList.toArray.map (·.toNat - 97)
  let M := if rev then mkApp2 (mkConst (G.cfg.base ++ `Table.dual)) G.X G.M else G.M
  let mut app := mkApp2 prior G.X M
  for i in perm do app := mkApp app G.pt[i]!
  let mut edges := #[]
  let mut req := Array.replicate G.n 31
  for e in p.edges do
    let i := perm[if rev then e.j else e.i]!
    let k := perm[if rev then e.i else e.j]!
    edges := edges.push (Edge.mk i k e.m)
    if i == G.n then req := req.set! k (mirror e.m)
    if k == G.n then req := req.set! i e.m
  return (⟨app,edges,req⟩, premise)

def rule (cfg : Config) (ns : Name) (i start : Nat) (spec : Spec) (step : String) (refs : List String) : CoreM Unit := do
  let n := spec.n
  let X := mkFVar (← mkFreshFVarId)
  let M := mkFVar (← mkFreshFVarId)
  let mut vars := #[X,M]
  let mut types := #[mkSort Level.one,mkApp (mkApp (mkConst ``Table) cfg.rules) X]
  let mut pt := #[]
  for _ in [:n+1] do pt := pt.push (mkFVar (← mkFreshFVarId))
  for i in [:n] do
    vars := vars.push pt[i]!
    types := types.push X
  let mut mat := Array.replicate n (Array.replicate n (Fact.mk 31 default))
  for ⟨i,j,m⟩ in spec.edges do
    let t := has cfg.rules X M pt[i]! pt[j]! m
    let pf := mkFVar (← mkFreshFVarId)
    vars := vars.push pf
    types := types.push t
    let rev := mkAppN (mkApp (mkConst ``Table.reverse) cfg.rules)
      #[X,M,pt[i]!,pt[j]!,lit m,lit (mirror m),refl (mirror m),pf]
    mat := mat.modify i (·.set! j ⟨m,pf⟩)
    mat := mat.modify j (·.set! i ⟨mirror m,rev⟩)
  let G : Board := ⟨cfg,X,M,pt,mat,n⟩
  let info ← refs.mapM (copy G ns start)
  let copies := (info.map Prod.fst).toArray
  let params := (info.filterMap Prod.snd).toArray
  let [x,y,a,b] := step.toList.map (·.toNat - 48) | throwError "bad challenge {step}"
  let z := pt[n]!
  let p := mkFVar (← mkFreshFVarId)
  let q := mkFVar (← mkFreshFVarId)
  let mut s := (pt.extract 0 n).map fun u => Fact.mk 31 (mkApp4 (mkApp (mkConst ``Table.all) cfg.rules) X M u z)
  s := (s.set! x ⟨2^a,p⟩).set! y ⟨2^b,q⟩
  let e ← solve G copies s
  let f := mkLambda `z .default X (mkLambda `p .default
    ((has cfg.rules X M pt[x]! z (2^a)).abstract #[z]) (mkLambda `q .default
    ((has cfg.rules X M pt[y]! z (2^b)).abstract #[z,p]) (e.abstract #[z,p,q])))
  let mut h := mat[x]![y]!
  if h.mask == 31 then h := ⟨31,mkApp4 (mkApp (mkConst ``Table.all) cfg.rules) X M pt[x]! pt[y]!⟩
  let pf := mkAppN (mkApp (mkConst ``Table.choose) cfg.rules)
    #[X,M,pt[x]!,pt[y]!,lit h.mask,lit a,lit b,refl h.mask,h.pf,f]
  let mut val := pf.abstract vars
  let mut ty := mkConst spec.name
  for j in [:vars.size] do
    let i := vars.size - 1 - j
    let t := types[i]!.abstractRange i vars
    val := mkLambda `v .default t val
  val := val.abstract (params.map Prod.fst)
  for (_,d) in params.reverse do
    val := mkLambda `arg .default d val
    ty := mkForall `arg .default d ty
  addDecl (.thmDecl {name := part ns "move" i, levelParams := [], type := ty, value := val})

def makeType (rules : Expr) (n : Nat) (masks : String) : Expr := Id.run do
  let mut props := #[]
  let mut k := 0
  let codes := masks.toList.toArray
  for j in [:n] do
    for i in [:j] do
      let m := codes[k]!.toNat - 64
      k := k + 1
      if m != 31 then
        let off := n + props.size - 1
        props := props.push (has rules (mkBVar (off+2)) (mkBVar (off+1))
          (mkBVar (off-i)) (mkBVar (off-j)) m)
  let mut ty := mkConst ``False
  for p in props.reverse do ty := mkForall `e .default p ty
  for i in [:n] do ty := mkForall `p .default (mkBVar (n-i)) ty
  ty := mkForall `M .default (mkApp (mkApp (mkConst ``Table) rules) (mkBVar 0)) ty
  return mkForall `X .default (mkSort Level.one) ty

elab "network_goals " id:ident offset:num data:str : command => do
  let ns := (← getCurrNamespace) ++ id.getId
  liftCoreM do
    let mut i := offset.getNat
    for line in data.getString.splitOn "\n" do
      if line.isEmpty then continue
      let [dim,masks] := line.splitOn " " | throwError "bad shape"
      let some n := dim.toNat? | throwError "bad size"
      let val := makeType (mkConst (ns.getPrefix ++ `rules)) n masks
      addDecl (.defnDecl {
        name := part ns "goal" i, levelParams := [], type := mkSort .zero
        value := val, hints := .abbrev, safety := .safe }) true
      i := i+1

elab "network_moves " id:ident batch:num offset:num data:str : command => do
  let ns := (← getCurrNamespace) ++ id.getId
  liftCoreM do
    let cfg ← config ns.getPrefix
    let mut i := offset.getNat
    for line in data.getString.splitOn "\n" do
      if line.isEmpty then continue
      let move :: deps := line.splitOn " " | throwError "bad move"
      rule cfg ns i batch.getNat (← getSpec ns i) move deps
      i := i+1

elab "network_chain " id:ident offset:num stop:num : command => do
  let ns := (← getCurrNamespace) ++ id.getId
  liftCoreM do
    for i in [offset.getNat:stop.getNat] do
      let name := part ns "move" i
      let some step := (← getEnv).find? name | throwError "unknown move {name}"
      let mut t := step.type
      let mut e := mkConst name
      while t.isForall do
        let .str _ arg := t.bindingDomain!.constName! | throwError "missing goal"
        let some j := (arg.drop 4).toString.toNat? | throwError "missing index"
        unless j < i do throwError "forward reference {j} in step {i}"
        e := mkApp e (mkConst (part ns "step" j))
        t := t.bindingBody!
      addDecl (.thmDecl {name := part ns "step" i, levelParams := [], type := t, value := e})

end RACatalog.S2N1.Network.Game
