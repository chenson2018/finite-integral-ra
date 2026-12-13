/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public meta import Lean.Elab.Tactic.ElabTerm
public import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Meta.MatchUtil

/-!
# Reconstructing clause deductions as Lean proof terms

A clause takes one argument per literal and returns `False`. An argument
`P → False` encodes a positive literal, and `P` a negative one. We read
these directly from the types of the initial proofs. Repeated applications
use an index table, e.g. `cases4 k r M p_ f_ withIndices "2 4  3 5"` uses
`p2 f4` and `p3 f5`.

Each following line lists earlier clauses, starting with a conflict.
Resolve it with the remaining clauses in order to find the assumptions
needed for that conflict. Working back through the line then gives
a proof by unit propagation under those assumptions. All references are
untrusted. The kernel checks the resulting applications, lambdas and lets.
-/

public meta section
namespace RACatalog.S0N2.RA79.ClauseProof
open Lean Meta Elab Tactic

private def numbers (s : String) : TacticM (Array Nat) := do
  let mut out := #[]
  for t in s.splitOn " " do
    if t.isEmpty then continue
    let some i := t.toNat? | throwError "invalid proof token {t}"
    out := out.push i
  return out

private def expand (stx : Syntax) (data : String) : TacticM (Array Syntax) := do
  let args ← numbers (data.replace "\n" " ")
  let mut terms := #[]
  let mut i := 0
  while i < args.size do
    let (term, next) ← StateT.run (stx.rewriteBottomUpM fun t => do
      unless t.isIdent do return t
      let root := t.getId.getRoot
      let .str _ s := root | return t
      unless s.endsWith "_" do return t
      let j ← get
      let some n := args[j]? | throwError "incomplete index table for {stx}"
      set (j + 1)
      let name := Name.mkSimple ((s.dropEnd 1).toString ++ toString n)
      return (mkIdentFrom t (t.getId.replacePrefix root name)).raw) i
    if next == i then throwError "no indexed locals in {stx}"
    i := next
    terms := terms.push term
  return terms

private structure Clause where
  lits : Array Int
  term : Expr
  deriving Inhabited

-- Probes and labels often have several names. For example the first
-- point in a frame is also its first high probe. Compare the arguments
-- of each predicate up to definitional equality once, so we need not
-- compare every pair of propositions in a large table.
private structure Atoms where
  ids : Std.HashMap Expr Nat := {}
  props : Array Expr := #[mkConst ``False]
  args : Std.HashMap Expr Expr := {}
  groups : Std.HashMap Name (List Expr) := {}

private def internArg (a : Atoms) (e : Expr) : MetaM (Atoms × Expr) := do
  if let some v := a.args[e]? then return (a, v)
  let ty := (← withReducible <| whnf (← inferType e)).getAppFn.constName?.getD Name.anonymous
  let group := a.groups.getD ty []
  for v in group do
    if ← withTransparency .default (isDefEq e v) then
      return ({ a with args := a.args.insert e v }, v)
  return ({ a with args := a.args.insert e e, groups := a.groups.insert ty (e :: group) }, e)

private def internApp (a : Atoms) (p : Expr) : MetaM (Atoms × Expr) := do
  let mut a := a
  let mut key := p.getAppFn
  for arg in p.getAppArgs do
    let (a', v) ← internArg a arg
    a := a'
    key := mkApp key v
  return (a, key)

private def intern (a : Atoms) (p : Expr) : MetaM (Atoms × Nat) := do
  let p := p.headBeta
  if let some i := a.ids[p]? then return (a, i)
  -- Comparisons have the form first M P Q = d. For the projected
  -- profiles a table entry can unfold to a whole existential, so compare
  -- those entries directly rather than comparing their indices.
  let (a, key) ← if let some (_, lhs, rhs) := p.eq? then do
      let (a, left) ← internApp a lhs
      let (a, right) ← internArg a rhs
      pure (a, mkApp2 p.appFn!.appFn! left right)
    else if (← whnf p).isAppOf ``Exists then internArg a p
    else internApp a p
  let id := a.ids.getD key a.props.size
  let props := if id == a.props.size then a.props.push p else a.props
  return ({ a with ids := (a.ids.insert key id).insert p id, props }, id)

private def inputType (atoms : Atoms) (x : Int) : Expr :=
  let a := atoms.props[x.natAbs]!
  if x > 0 then mkNot a else a

private def premise (atoms : Atoms) (stx : Syntax) : TacticM (Atoms × Clause) := do
  let t ← withoutModifyingState <| Term.elabTermAndSynthesize stx none
  let t ← instantiateMVars t
  let mut ty ← instantiateMVars (← inferType t)
  let mut atoms := atoms
  let mut lits := #[]
  while !ty.isFalse do
    unless ty.isForall do ty ← whnf ty
    if ty.isFalse then break
    unless ty.isForall do throwError "expected a clause argument in {ty}"
    let arg := ty.bindingDomain!
    let neg ← matchNot? arg
    let (updated, id) ← intern atoms (← zetaReduce (neg.getD arg))
    atoms := updated
    lits := lits.push (if neg.isSome then (id : Int) else -(id : Int))
    ty := ty.bindingBody!
  return (atoms, ⟨lits, t⟩)

private def deduction (atoms : Atoms) (cs : Array Clause) (base : Nat) (ids : Array Nat) :
    TacticM Clause := do
  if ids.isEmpty then throwError "empty resolution chain"
  let mut pending : Std.HashSet Int := {}
  let mut holes := #[]
  for id in ids do
    let some c := cs[id]? | throwError "unknown clause {id}"
    let mut hole := c.lits.size
    if !holes.isEmpty then
      let some j := c.lits.findIdx? (fun x => pending.contains (-x))
        | throwError "cannot resolve clause {id} in step {cs.size}\n\
            {c.lits.map (inputType atoms)}\n{pending.toArray.map (inputType atoms)}"
      hole := j
      pending := pending.erase (-c.lits[j]!)
    for j in [:c.lits.size] do
      if j != hole then pending := pending.insert c.lits[j]!
    holes := holes.push hole
  -- The unresolved literals are precisely the inputs to the new clause.
  -- Apply the reasons in reverse order, binding each newly forced fact.
  let lits := pending.toArray
  let mut known : Std.HashMap Int Nat := {}
  for i in [:lits.size] do
    known := known.insert (-lits[i]!) i
  let mut steps : Array (Expr × Expr) := #[]
  let mut term := mkConst ``False
  for offset in [:ids.size] do
    let i := ids.size - 1 - offset
    let id := ids[i]!
    let c := cs[id]!
    let hole := holes[i]!
    let count := lits.size + steps.size
    let extra := if hole < c.lits.size then 1 else 0
    let mut t := if id < base then c.term else mkBVar (cs.size + count + extra - id - 1)
    for j in [:c.lits.size] do
      if j == hole then
        t := mkApp t (mkBVar 0)
      else
        let some index := known[-c.lits[j]!]?
          | throwError "missing premise for {c.lits[j]!} at {i}"
        t := mkApp t (mkBVar (count + extra - index - 1))
    if hole == c.lits.size then
      term := t
      break
    let x := c.lits[hole]!
    t := mkLambda `h .default (inputType atoms x) t
    if x > 0 then
      t := mkApp2 (mkConst ``Classical.byContradiction) (inputType atoms (-x)) t
    known := known.insert x count
    steps := steps.push (inputType atoms (-x),t)
  for (ty,val) in steps.reverse do
    term := mkLet `h ty val term true
  for x in lits.reverse do
    term := mkLambda `a .default (inputType atoms x) term
  return ⟨lits,term⟩

syntax rupPremise := term (" withIndices " str)?

elab "closeRup" "[" roots:rupPremise,* "]" data:str : tactic => withMainContext do
  let mut cs := #[]
  let mut atoms : Atoms := {}
  for root in roots.getElems do
    let `(rupPremise| $stx:term $[withIndices $args:str]?) := root | throwUnsupportedSyntax
    let terms ← match args with
      | none => pure #[stx.raw]
      | some s => expand stx s.getString
    for t in terms do
      let (updated, c) ← premise atoms t
      atoms := updated
      cs := cs.push c
  let base := cs.size
  for line in data.getString.splitOn "\n" do
    if line.isEmpty then continue
    cs := cs.push (← deduction atoms cs base (← numbers line))
  unless cs.size > base && cs.back!.lits.isEmpty do
    throwError "expected a final contradiction"
  let mut t := cs.back!.term
  for i in [1:cs.size-base] do
    let c := cs[cs.size - i - 1]!
    let mut ty := mkConst ``False
    for x in c.lits.reverse do
      ty := mkForall `a .default (inputType atoms x) ty
    t := mkLet `h ty c.term t true
  let g ← getMainGoal
  g.assign t
  replaceMainGoal []

end RACatalog.S0N2.RA79.ClauseProof
