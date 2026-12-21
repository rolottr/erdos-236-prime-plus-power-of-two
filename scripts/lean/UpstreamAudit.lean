/-
Out-of-band audit for a pinned upstream declaration that cannot be imported next to the library's
declaration of the same name. Run by scripts/upstream_audit.py as

  lean --run scripts/lean/UpstreamAudit.lean --nonce N --path P1:P2 --upstream MODULE
       --local M1,M2 --def UP.NAME:LOCAL.NAME [--def ...] --stmt UP.THM:LOCAL.PROP [--stmt ...]
       --notdefeq UP.NAME:LOCAL.NAME [--notdefeq ...]

with the toolchain's own `lean`. Two environments are loaded separately, as data (`importModules` with
`loadExts := false`: the modules' macros, elaborators and commands do not run): the upstream module, and
the library's modules. The kernel then compares, in the library environment,

  --def      the upstream definition with the library definition: types definitionally equal, the same
             universe parameters, and values definitionally equal;
  --stmt     the upstream theorem's type with the library statement (a `Prop`-valued definition, unfolded
             by the kernel), by definitional equality;
  --notdefeq a pair that must NOT be definitionally equal: a planted misreading, so that the comparison is
             known to be able to fail.

Every audited upstream name must be declared in the pinned upstream module, and for every audited pair the
audit also checks non-shadowing: each constant that the upstream expression mentions, transitively, must
be declared in the same module, with the same type and value, in both environments, except the audited
names themselves (which are the pairs being compared).

Output lines (tab-separated, each starting with the --nonce so that nothing else printing to the same
stream can pass for the audit): UPSTREAM KIND name kind | UPSTREAM MODULE name module |
UPSTREAM TYPE OK a b | UPSTREAM TYPE FAIL a b | UPSTREAM DEFEQ OK a b | UPSTREAM DEFEQ FAIL a b |
UPSTREAM SHADOW OK name count | UPSTREAM CONTROL OK a b (not defeq) |
UPSTREAM CONTROL FAIL a b (defeq although it must not be) | UPSTREAM FAIL reason.
Exit 0 if every check passed, 1 otherwise.
-/
import Lean
open Lean

def splitList (s : String) : List String := (s.splitOn ",").filter (· ≠ "")

def argOf (args : List String) (flag : String) : Option String :=
  match args.dropWhile (· ≠ flag) with
  | _ :: v :: _ => some v
  | _ => none

/-- The argument that follows every occurrence of `flag`. -/
def argsOf (args : List String) (flag : String) : List String :=
  (args.zip (args.drop 1)).filterMap fun (a, b) => if a == flag then some b else none

/-- `A.B:C.D` -> `(A.B, C.D)` -/
def pairOf (s : String) : Except String (Name × Name) :=
  match s.splitOn ":" with
  | [a, b] => Except.ok (a.toName, b.toName)
  | _ => Except.error ("expected NAME:NAME, got " ++ s)

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | .inductInfo _ => "inductive" | .quotInfo _ => "quot"

/-- The type, and the value when there is one, of a constant. -/
def typeOf (c : ConstantInfo) : Expr := c.type
def valueOf? (c : ConstantInfo) : Option Expr := c.value?

/- Every constant an expression mentions, transitively. -/
mutual
  partial def walkExpr (env : Environment) : Expr → StateM NameSet Unit := fun e => do
    e.getUsedConstants.forM (walkConst env)
  partial def walkConst (env : Environment) : Name → StateM NameSet Unit := fun c => do
    if (← get).contains c then
      return
    modify (·.insert c)
    match env.find? c with
    | some (.axiomInfo v) => walkExpr env v.type
    | some (.defnInfo v) => walkExpr env v.type; walkExpr env v.value
    | some (.thmInfo v) => walkExpr env v.type; walkExpr env v.value
    | some (.opaqueInfo v) => walkExpr env v.type; walkExpr env v.value
    | some (.ctorInfo v) => walkExpr env v.type
    | some (.recInfo v) => walkExpr env v.type
    | some (.inductInfo v) => walkExpr env v.type; v.ctors.forM (walkConst env)
    | some (.quotInfo v) => walkExpr env v.type
    | none => pure ()
end

/-- The constants mentioned by an expression, transitively. -/
def usedConstants (env : Environment) (e : Expr) : NameSet :=
  ((walkExpr env e).run {}).2

unsafe def main (args : List String) : IO UInt32 := do
  let nonce := (argOf args "--nonce").getD ""
  let out (line : String) : IO Unit := IO.println s!"{nonce}\t{line}"
  let sysroot ← findSysroot
  let projectPaths : System.SearchPath := System.SearchPath.parse ((argOf args "--path").getD "")
  searchPathRef.set ((← getBuiltinSearchPath sysroot) ++ projectPaths)
  let upMod := ((argOf args "--upstream").getD "").toName
  let loMods := splitList ((argOf args "--local").getD "")
  if upMod.isAnonymous || loMods.isEmpty then
    out "FAIL\t--upstream and --local are required"
    return 1
  let envUp ← importModules #[({ module := upMod } : Import)] {} (loadExts := false)
  let envLo ← importModules ((loMods.map fun m => ({ module := m.toName } : Import)).toArray) {} (loadExts := false)
  let envLo := envLo.setExporting false
  -- one kernel comparison; `true` when the result is what the caller asked for
  let check (label : String) (mustEqual : Bool) (a b : Name) (ea eb : Expr) : IO Bool := do
    match Kernel.isDefEq envLo {} ea eb with
    | .ok equal =>
      if equal == mustEqual then
        out (s!"{label} OK\t{a}\t{b}" ++ (if mustEqual then "" else "\tnot defeq"))
        return true
      out (s!"{label} FAIL\t{a}\t{b}\t" ++
        (if mustEqual then "not definitionally equal" else "definitionally equal although it must not be"))
      return false
    | .error e =>
      out s!"FAIL\tthe kernel could not compare {a} and {b}: {← (e.toMessageData {}).toString}"
      return false
  -- the upstream expression and the library expression of an audited pair
  let exprOfUp (a : Name) : Option Expr := (envUp.find? a).map fun
    | .defnInfo v => v.value | .thmInfo v => v.type | _ => .const .anonymous []
  let exprOfLo (b : Name) : Option Expr := (envLo.find? b).map fun
    | .defnInfo v => v.value | .thmInfo v => v.type | _ => .const .anonymous []
  -- non-shadowing: every constant the upstream expression mentions is the same constant in both
  -- environments, except the audited upstream names, which must come from the pinned module
  let audited : NameSet := (argsOf args "--def" ++ argsOf args "--stmt" ++ argsOf args "--notdefeq").foldl
    (fun acc s => match pairOf s with | .ok (a, _) => acc.insert a | .error _ => acc) {}
  let shadow (a : Name) (parts : List Expr) : IO Bool := do
    let mut bad := false
    let mut count := 0
    for e in parts do
      for c in usedConstants envUp e do
        if audited.contains c then
          if moduleOf envUp c != upMod then
            out s!"FAIL\t{c}, used by {a}, is declared in {moduleOf envUp c}, not in the pinned module {upMod}"
            bad := true
        else
          count := count + 1
          match envUp.find? c, envLo.find? c with
          | some u, some l =>
            if kindOf u != kindOf l || u.levelParams != l.levelParams || typeOf u != typeOf l || valueOf? u != valueOf? l then
              out s!"FAIL\t{c}, used by {a}, is not the same declaration upstream and in the library"
              bad := true
            else if moduleOf envUp c != moduleOf envLo c then
              out s!"NOTE\t{c}, used by {a}: the same declaration, attributed to {moduleOf envUp c} upstream and to {moduleOf envLo c} in the library"
          | some _, none =>
            out s!"FAIL\t{c}, used by {a}, is not declared in the library environment"
            bad := true
          | none, _ =>
            out s!"FAIL\t{c}, used by {a}, is unknown in the upstream environment"
            bad := true
    if bad then
      return false
    out s!"SHADOW OK\t{a}\t{count}"
    return true
  let mut bad := false
  for s in argsOf args "--def" do
    match pairOf s with
    | .error e =>
      out ("FAIL\t--def " ++ e)
      bad := true
    | .ok (a, b) =>
      match envUp.find? a, envLo.find? b with
      | some (.defnInfo ua), some (.defnInfo lb) =>
        out s!"KIND\t{a}\t{kindOf (.defnInfo ua)}"
        out s!"MODULE\t{a}\t{moduleOf envUp a}"
        if moduleOf envUp a != upMod then
          out s!"FAIL\t{a} is declared in {moduleOf envUp a}, not in the pinned module {upMod}"
          bad := true
        if ua.levelParams != lb.levelParams then
          out s!"FAIL\tuniverse parameters differ: {ua.levelParams} upstream, {lb.levelParams} in the library"
          bad := true
        if !(← check "TYPE" true a b ua.type lb.type) then
          bad := true
        if !(← check "DEFEQ" true a b ua.value lb.value) then
          bad := true
        if !(← shadow a [ua.type, ua.value]) then
          bad := true
      | _, _ =>
        out s!"FAIL\t{a} is not an upstream definition or {b} is not a library definition"
        bad := true
  for s in argsOf args "--stmt" do
    match pairOf s with
    | .error e =>
      out ("FAIL\t--stmt " ++ e)
      bad := true
    | .ok (a, b) =>
      match envUp.find? a, envLo.find? b with
      | some (.thmInfo ut), some (.defnInfo ld) =>
        out s!"KIND\t{a}\t{kindOf (.thmInfo ut)}"
        out s!"MODULE\t{a}\t{moduleOf envUp a}"
        if moduleOf envUp a != upMod then
          out s!"FAIL\t{a} is declared in {moduleOf envUp a}, not in the pinned module {upMod}"
          bad := true
        if !(← check "DEFEQ" true a b ut.type ld.value) then
          bad := true
        if !(← shadow a [ut.type]) then
          bad := true
      | _, _ =>
        out s!"FAIL\t{a} is not an upstream theorem or {b} is not a library definition"
        bad := true
  for s in argsOf args "--notdefeq" do
    match pairOf s with
    | .error e =>
      out ("FAIL\t--notdefeq " ++ e)
      bad := true
    | .ok (a, b) =>
      match exprOfUp a, exprOfLo b with
      | some ea, some eb =>
        if !(← check "CONTROL" false a b ea eb) then
          bad := true
      | _, _ =>
        out s!"FAIL\t{a} and {b} must be a definition or a theorem on each side for --notdefeq"
        bad := true
  return if bad then 1 else 0
