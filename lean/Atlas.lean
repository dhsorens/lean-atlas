/-
Lean Atlas: the back end.

A script, run inside a Lake project with

    lake env lean --run Atlas.lean <command>

It loads the project's built modules and answers questions about a declaration: its hypotheses
and conclusion, what its statement and its proof depend on, what depends on it, and the axioms
it rests on. It reads the build output only, so it needs no change to the project.

Run it with `--help` for the commands.
-/
import Lean

open Lean Meta System

namespace Atlas

/-! ## Text

Lean's string functions have changed from version to version, and this script runs with
whichever Lean the project uses, so it keeps to the oldest of them. -/

def ofChars (cs : List Char) : String := cs.foldl String.push ""
def dropChars (s : String) (k : Nat) : String := ofChars (s.toList.drop k)
def dropEndChars (s : String) (k : Nat) : String := ofChars (s.toList.take (s.length - k))
def trimText (s : String) : String :=
  ofChars ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-! ## Modules and where they come from -/

/-- Where a module comes from. -/
structure Origin where
  /-- `project`, `dependency` or `core`. -/
  kind : String
  /-- The package directory name of a dependency. -/
  package : Option String := none

structure Ctx where
  env : Environment
  /-- By module index. -/
  origins : Array Origin
  srcPath : Lean.SearchPath
  /-- The directory the script runs in, which file names are shown relative to. -/
  cwd : String
  /-- Source file of each module, found on demand. -/
  files : IO.Ref (Std.HashMap Name (Option String))
  /-- For each declaration of the project, the declarations of the project that use it. -/
  usedBy : IO.Ref (Option (Std.HashMap Name NameSet))
  /-- Where modules could not be loaded together: the module kept, the others, and the name
  they all declare. -/
  clashes : Array (Name × Array Name × String) := #[]

abbrev M := ReaderT Ctx IO

private def packagesMarker : String :=
  s!"{FilePath.pathSeparator}.lake{FilePath.pathSeparator}packages{FilePath.pathSeparator}"

/-- The origin of a build directory or of a file in one. -/
def originOfPath (sysroot : String) (path : String) : Origin :=
  if path.startsWith sysroot then { kind := "core" }
  else match path.splitOn packagesMarker with
    | _ :: rest :: _ =>
      let pkg := (rest.splitOn FilePath.pathSeparator.toString).headD ""
      { kind := "dependency", package := some pkg }
    | _ => { kind := "project" }

/-- The modules built under a directory of the search path. -/
partial def modulesUnder (root : FilePath) : IO (Array Name) := do
  let rec go (dir : FilePath) (pre : Name) (acc : Array Name) : IO (Array Name) := do
    let mut acc := acc
    for entry in ← dir.readDir do
      if ← entry.path.isDir then
        acc ← go entry.path (.str pre entry.fileName) acc
      else if entry.fileName.endsWith ".olean" then
        acc := acc.push (.str pre (dropEndChars entry.fileName 6))
    return acc
  if ← root.isDir then go root .anonymous #[] else return #[]

def moduleOf (n : Name) : M (Option (Name × Origin)) := do
  let ctx ← read
  let some idx := ctx.env.getModuleIdxFor? n | return none
  let some mod := ctx.env.header.moduleNames[idx.toNat]? | return none
  return some (mod, ctx.origins[idx.toNat]?.getD { kind := "core" })

def fileOf (mod : Name) : M (Option String) := do
  let ctx ← read
  if let some f := (← ctx.files.get)[mod]? then return f
  -- Each source directory is tried: packages can share the first part of a module name.
  let mut f := none
  for dir in ctx.srcPath do
    let p := modToFilePath dir mod "lean"
    if ← p.pathExists then
      f := some (← IO.FS.realPath p).toString
      break
  ctx.files.modify (·.insert mod f)
  return f

/-! ## Names -/

/-- A name as JSON that reads back exactly, private names included. -/
def nameToId : Name → Json
  | n => Json.arr (go n #[]).reverse
where
  go : Name → Array Json → Array Json
    | .anonymous, acc => acc
    | .str p s, acc => go p (acc.push (Json.str s))
    | .num p k, acc => go p (acc.push (Json.num k))

def nameOfId (j : Json) : Except String Name := do
  let parts ← j.getArr?
  parts.foldlM (init := Name.anonymous) fun n part =>
    match part with
    | .str s => pure (.str n s)
    | .num k => pure (.num n k.mantissa.toNat)
    | _ => throw "a name is a list of strings and numbers"

def displayName (n : Name) : String :=
  (privateToUserName n).toString

/-- A constant of the type's own machinery, shown as the type. -/
def isTypeAux (env : Environment) (n : Name) : Bool :=
  isAuxRecursor env n || isNoConfusion env n || isRecCore env n ||
    match n with
    | .str p s => env.contains p && generated.contains s
    | _ => false
where
  /-- The lemmas Lean states for a definition or a type without being asked. -/
  generated : List String :=
    ["eq_def", "eq_unfold", "induct", "induct_unfolding", "fun_cases", "fun_cases_unfolding",
     "sizeOf_spec", "injEq", "inj", "congr_simp", "ext_iff"]

/-- A constant the elaborator made for another declaration: a proof it set aside, a matcher,
an equation lemma. -/
def isDetail (env : Environment) (n : Name) : Bool :=
  (privateToUserName n).isInternalDetail || isMatcherCore env n

/-- The declaration a constant is shown as: itself, or the one it was made for. -/
partial def owner (env : Environment) (n : Name) : Name :=
  if isDetail env n || isTypeAux env n then
    let p := n.getPrefix
    if p.isAnonymous then n
    else if env.contains p then owner env p
    else if env.contains (privateToUserName p) then
      -- A public declaration's details can have private names,
      owner env (privateToUserName p)
    else
      -- and a private declaration's details public ones.
      let hidden := (env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?)
        |>.map (mkPrivateNameCore · p)
      match hidden with
      | some q => if env.contains q then owner env q else n
      | none => n
  else n

def usedConstants (ci : ConstantInfo) : Array Name :=
  let inType := ci.type.getUsedConstants
  match ci.value? (allowOpaque := true) with
  | some v => inType ++ v.getUsedConstants
  | none => inType

/-- The declarations a set of constants stands for: details are followed into what they use,
and a type's machinery is read as the type. -/
partial def resolve (env : Environment) (self : Name) (seed : Array Name) : NameSet :=
  let rec go (todo : List Name) (seen : NameSet) (out : NameSet) : NameSet :=
    match todo with
    | [] => out
    | n :: todo =>
      if seen.contains n then go todo seen out
      else
        let seen := seen.insert n
        if isTypeAux env n then
          let o := owner env n
          go todo seen (if o == self then out else out.insert o)
        else if isDetail env n then
          match env.find? n with
          | some ci => go ((usedConstants ci).toList ++ todo) seen out
          | none => go todo seen out
        else go todo seen (if n == self then out else out.insert n)
  go seed.toList {} {}

/-! ## Axioms -/

/-- The tactic that had a statement taken as an axiom on the word of compiled code: the
`native_decide` of `foo._native.native_decide.ax_1_1`. -/
def nativeTactic? (n : Name) : Option String :=
  go n.components
where
  go : List Name → Option String
    | .str _ "_native" :: .str _ tactic :: _ => some tactic
    | _ :: rest => go rest
    | [] => none

/-- Lean's axioms that say compiled code is to be believed. Before each tactic stated an
axiom of its own, `native_decide` and `bv_decide` both rested on these. -/
def compilerAxioms : List Name := [`Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

/-- The tactic by which a declaration's own proof rests on compiled code, if it does; the
axiom, where the tactic cannot be told. -/
partial def compiledBy (env : Environment) (ci : ConstantInfo) : Option String :=
  let rec go (todo : List Name) (seen : NameSet) (found : Option String) : Option String :=
    match todo with
    | [] => found
    | n :: todo =>
      if seen.contains n then go todo seen found
      else
        let seen := seen.insert n
        let last := match n with
          | .str _ s => s
          | _ => ""
        if compilerAxioms.contains n then go todo seen (found <|> some n.toString)
        else if !isDetail env n then go todo seen found
        else if (nativeTactic? n).isSome then nativeTactic? n
        -- What the two tactics left behind when they shared Lean's axioms.
        else if last.startsWith "_nativeDecide" then some "native_decide"
        else if last.startsWith "_reflection_def" || last.startsWith "_cert_def" then
          some "bv_decide"
        else match env.find? n with
          | some d => go ((usedConstants d).toList ++ todo) seen found
          | none => go todo seen found
  go (usedConstants ci).toList {} none

private def unchecked : String :=
  "The kernel, which checks every other proof, does not check the computation: the result \
   is as sound as the compiler and every `@[implemented_by]` and `@[extern]` function the \
   code runs."

/-- What Lean's own axioms say, in words. -/
def aboutAxiom (n : Name) : Option String :=
  if n == ``propext then some
    "Propositional extensionality: two propositions that each imply the other are equal. \
     One of Lean's three standard axioms."
  else if n == ``Classical.choice then some
    "The axiom of choice: from a proof that a type has an element, an element of it. The \
     law of the excluded middle and proof by contradiction follow from it. One of Lean's \
     three standard axioms."
  else if n == ``Quot.sound then some
    "Soundness of quotients: two elements that are related are equal in the quotient. One \
     of Lean's three standard axioms."
  else if n == ``sorryAx then some
    "What `sorry` stands for. It proves any statement, so a result that rests on it is not \
     proved."
  else if compilerAxioms.contains n then some <|
    "Trust in the compiler: what compiled code computes is taken as the value of the term. \
     `native_decide` and `bv_decide` rest on it in older versions of Lean. " ++ unchecked
  else match nativeTactic? n with
    | some "native_decide" => some <|
      "Stated by `native_decide`: the statement was decided by compiling the decision \
       procedure and running it. " ++ unchecked
    | some "bv_decide" => some <|
      "Stated by `bv_decide`: a SAT solver found the proof, and its certificate was checked \
       by compiled code. " ++ unchecked
    | some tactic => some <|
      s!"Stated by `{tactic}`, on the word of compiled code. " ++ unchecked
    | none => none

/-! ## Describing a declaration -/

def kindOf (env : Environment) (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _ => "theorem"
  | .defnInfo _ => if isInstanceCore env ci.name then "instance" else "def"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => if isStructure env ci.name then "structure" else "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

def rangeOf (n : Name) : M (Option DeclarationRanges) := do
  return declRangeExt.find? (level := .server) (← read).env n <|>
    declRangeExt.find? (← read).env n

/-- The short form of a declaration, as it appears in a list. -/
def summary (n : Name) : M Json := do
  let env := (← read).env
  let mut fields : List (String × Json) := [("id", nameToId n), ("name", displayName n)]
  if let some ci := env.find? n then
    fields := fields ++ [("kind", Json.str (kindOf env ci))]
    if ci matches .axiomInfo _ then
      -- The class an axiom falls in, and the name it is judged under: its own, or for
      -- what a tactic stated, the tactic's.
      let project := (← moduleOf n).any (·.2.kind == "project")
      let (cls, rule) :=
        if n == ``sorryAx then ("sorry", displayName n)
        else if [``propext, ``Classical.choice, ``Quot.sound].contains n then
          ("standard", displayName n)
        else if compilerAxioms.contains n then ("compiled", displayName n)
        else match nativeTactic? n with
          | some tactic => ("compiled", tactic)
          | none => (if project then "project" else "other", displayName n)
      fields := fields ++ [("axiomClass", Json.str cls), ("rule", Json.str rule)]
      if let some about := aboutAxiom n then fields := fields ++ [("about", Json.str about)]
  if let some (mod, origin) ← moduleOf n then
    fields := fields ++ [("module", toJson mod), ("origin", Json.str origin.kind)]
    if let some pkg := origin.package then fields := fields ++ [("package", Json.str pkg)]
    if let some file ← fileOf mod then fields := fields ++ [("file", Json.str file)]
  if let some r ← rangeOf n then
    fields := fields ++ [("line", toJson r.range.pos.line),
      ("endLine", toJson r.range.endPos.line),
      ("selectionLine", toJson r.selectionRange.pos.line),
      ("selectionColumn", toJson r.selectionRange.pos.column)]
  return Json.mkObj fields

def summaries (names : NameSet) : M (Array Json) := do
  let sorted := names.toArray.qsort fun a b => displayName a < displayName b
  sorted.mapM summary

def runMeta (x : MetaM α) (currNamespace : Name := .anonymous) : M α := do
  let ctx : Core.Context :=
    { fileName := "<atlas>", fileMap := default, maxHeartbeats := 0, currNamespace,
      options := ({} : Options).setBool `pp.fieldNotation.generalized true }
  let (a, _) ← (x.run' {} {}).toIO ctx { env := (← read).env }
  return a

private def pp (e : Expr) (width : Nat) : MetaM String := do
  try return (← ppExpr e).pretty width
  catch _ => return "(could not be displayed)"

/-- The hypotheses and the conclusion of a statement. -/
def statement (type : Expr) (width : Nat) : MetaM (Array Json × String) :=
  forallTelescope type fun xs body => do
    let mut binders := #[]
    for x in xs do
      let decl ← x.fvarId!.getDecl
      let isHyp ← try isProp decl.type catch _ => pure false
      let kind :=
        if decl.binderInfo.isInstImplicit then "instance"
        else if isHyp then "hypothesis" else "variable"
      binders := binders.push <| Json.mkObj [
        ("name", decl.userName.eraseMacroScopes.toString),
        ("anonymous", decl.userName.hasMacroScopes),
        ("type", ← pp decl.type (width - 8)),
        ("kind", kind),
        ("implicit", !decl.binderInfo.isExplicit)]
    return (binders, ← pp body width)

/-- For each declaration of the project, the declarations of the project that use it. -/
def usedByIndex : M (Std.HashMap Name NameSet) := do
  let ctx ← read
  if let some index ← ctx.usedBy.get then return index
  let env := ctx.env
  let isProject (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => (ctx.origins[idx.toNat]?.map (·.kind)) == some "project"
    | none => false
  let index := env.constants.map₁.fold (init := ({} : Std.HashMap Name NameSet)) fun index n ci =>
    if !isProject n then index
    else
      let user := owner env n
      (usedConstants ci).foldl (init := index) fun index used =>
        -- A detail of another declaration says nothing about that declaration.
        if isDetail env used && owner env used != user then index
        else
          let target := owner env used
          if target == user || !isProject target then index
          else index.alter target fun s => some ((s.getD {}).insert user)
  ctx.usedBy.set (some index)
  return index

/-- An axiom as it appears under what rests on it: with what it states. -/
def axiomEntry (n : Name) : M Json := do
  let env := (← read).env
  let base ← summary n
  let some ci := env.find? n | return base
  let statement ← runMeta (pp ci.type 200) (privateToUserName n).getPrefix
  return base.mergeObj <| Json.mkObj [
    ("statement", statement),
    ("doc", match ← findDocString? env n with | some d => Json.str d | none => Json.null)]

def describe (n : Name) (width : Nat := 100) : M Json := do
  let env := (← read).env
  let some ci := env.find? n | throw <| IO.userError s!"unknown declaration '{n}'"
  let base ← summary n
  let inStatement := resolve env n ci.type.getUsedConstants
  let inProof := match ci.value? (allowOpaque := true) with
    | some v => (resolve env n v.getUsedConstants).filter (!inStatement.contains ·)
    | none => {}
  let (binders, conclusion) ← runMeta (statement ci.type width) (privateToUserName n).getPrefix
  let axioms ← runMeta (collectAxioms n)
  let usedBy := (← usedByIndex).getD n {}
  let extra := Json.mkObj [
    ("doc", match ← findDocString? env n with | some d => Json.str d | none => Json.null),
    ("binders", Json.arr binders),
    ("conclusion", conclusion),
    ("axioms", toJson (axioms.map displayName)),
    ("axiomDeps", Json.arr (← axioms.mapM axiomEntry)),
    ("sorry", axioms.contains ``sorryAx),
    ("sorryHere", (usedConstants ci).contains ``sorryAx ||
      (resolve env n (usedConstants ci)).contains ``sorryAx),
    ("statementDeps", Json.arr (← summaries inStatement)),
    ("proofDeps", Json.arr (← summaries inProof)),
    ("usedBy", Json.arr (← summaries usedBy))]
  return base.mergeObj extra

/-- The declarations written in a module, in source order. -/
def declsOfModule (mod : Name) : M (Array (Name × DeclarationRanges)) := do
  let env := (← read).env
  let some idx := env.getModuleIdx? mod
    | throw <| IO.userError s!"module '{mod}' is not built, or is not part of this project"
  let names := env.constants.map₁.fold (init := #[]) fun acc n _ =>
    if env.getModuleIdxFor? n == some idx && !isDetail env n && !isTypeAux env n then acc.push n
    else acc
  let mut out := #[]
  for n in names do
    if let some r ← rangeOf n then out := out.push (n, r)
  return out.qsort fun a b => a.2.range.pos.line < b.2.range.pos.line

/-- The declaration around a line: the innermost one whose source contains it. -/
def declAt (mod : Name) (line : Nat) : M Name := do
  let decls ← declsOfModule mod
  let inside := decls.filter fun (_, r) => r.range.pos.line ≤ line && line ≤ r.range.endPos.line
  let size (r : DeclarationRanges) := r.range.endPos.line - r.range.pos.line
  match inside.foldl (init := none) fun best d =>
      match best with
      | some (b : Name × DeclarationRanges) => if size d.2 < size b.2 then some d else best
      | none => some d with
  | some (n, _) => return n
  | none => throw <| IO.userError s!"no declaration at line {line} of '{mod}'"

/-! ## Loading the project -/

/-- Metadata read once from the project's built `.olean` files before loading them. -/
structure ProjectInfo where
  /-- Project modules whose `.olean` file could be read by this version of Lean. -/
  readable : NameSet
  /-- Imports of each readable project module that belong to the project. -/
  projectImports : Std.HashMap Name (Array Name)
  /-- Full imports of each readable project module, to pre-seed dependency traversal. -/
  allImports : Std.HashMap Name (Array Name)
  /-- Declarations written in each readable project module. -/
  constNames : Std.HashMap Name (Array Name)

/-- Reads each built project `.olean` once. A file left by another version of Lean cannot be
read and counts as not built. -/
def readProjectInfo (built : Array Name) : IO ProjectInfo := do
  let projectRoots : NameSet := built.foldl (init := {}) fun s m => s.insert m.getRoot
  let mut readable : NameSet := {}
  let mut projectImports : Std.HashMap Name (Array Name) := {}
  let mut allImports : Std.HashMap Name (Array Name) := {}
  let mut constNames : Std.HashMap Name (Array Name) := {}
  -- Whether a module from outside the project is there to import.
  let mut found : Std.HashMap Name Bool := {}
  for m in built do
    try
      let (data, _) ← readModuleData (← findOLean m)
      let imps := data.imports.map (·.module)
      -- A file left by an earlier build can import a dependency the project has dropped: it
      -- counts as not built.
      let mut complete := true
      for i in imps do
        unless projectRoots.contains i.getRoot do
          let there ← match found[i]? with
            | some there => pure there
            | none =>
              let there ← try (← findOLean i).pathExists catch _ => pure false
              found := found.insert i there
              pure there
          unless there do complete := false
      if complete then
        readable := readable.insert m
        projectImports := projectImports.insert m (imps.filter (projectRoots.contains ·.getRoot))
        allImports := allImports.insert m imps
        constNames := constNames.insert m data.constNames
    catch _ => pure ()
  return { readable, projectImports, allImports, constNames }

/-- The modules whose imports within the project are all built and none of which is in
`without`. A project that is partly built is read as far as it goes. -/
def loadable (built : Array Name) (info : ProjectInfo) (without : NameSet) : Array Name := Id.run do
  let mut good : NameSet := {}
  for m in built do
    if info.readable.contains m && !without.contains m then
      good := good.insert m
  let mut changed := true
  while changed do
    changed := false
    for m in built do
      if good.contains m && (info.projectImports.getD m #[]).any (!good.contains ·) then
        good := good.erase m
        changed := true
  return built.filter (good.contains ·)

/-- The text between the first and the last `'` of `s`, as a name. The name itself can end in
`'`: the message for `foo'` says `'foo''`. -/
def quotedName? (s : String) : Option Name :=
  let cs := (trimText s).toList
  match cs, cs.getLast? with
  | '\'' :: _ :: _, some '\'' => some (ofChars (cs.drop 1).dropLast).toName
  | _, _ => none

/-- The two modules an import failed on because both declare one name: the one being
loaded, the one that had the name already, and the name if it can be read. -/
def clash? (message : String) : Option (Name × Name × Option Name) :=
  match message.splitOn "import " with
  | _ :: rest :: _ =>
    match rest.splitOn " failed, environment already contains" with
    | mod :: after :: _ =>
      match after.splitOn " from " with
      | before :: other :: _ =>
        some (mod.toName, (ofChars (other.toList.takeWhile fun c => !c.isWhitespace)).toName,
          quotedName? before)
      | _ => none
    | _ => none
  | _ => none

/-- The imports of any module, read from its file once. -/
def importsOf (seen : IO.Ref (Std.HashMap Name (Array Name))) (m : Name) : IO (Array Name) := do
  if let some imports := (← seen.get)[m]? then return imports
  let imports ← try
      let (data, _) ← readModuleData (← findOLean m)
      pure (data.imports.map (·.module))
    catch _ => pure #[]
  seen.modify (·.insert m imports)
  return imports

private def isCoreRoot (n : Name) : Bool :=
  n == `Init || n == `Std || n == `Lean || n == `Lake

/-- Whether a module is, or imports through any number of others, the module `goal`.
When `goal` is a project module, only project-local imports are followed: dependencies
cannot import the project, so external `.olean` files need not be read. This assumes that no
dependency needs a package that is counted as part of the project. When `goal` is not in
Lean's core, modules of the core are not followed either, as the core imports nothing else. -/
partial def reaches (info : ProjectInfo) (seen : IO.Ref (Std.HashMap Name (Array Name)))
    (known : IO.Ref (Std.HashMap Name Bool)) (goal : Name) (m : Name) : IO Bool := do
  if m == goal then return true
  if let some r := (← known.get)[m]? then return r
  if !isCoreRoot goal.getRoot && isCoreRoot m.getRoot then
    known.modify (·.insert m false)
    return false
  known.modify (·.insert m false)
  let next ←
    if info.readable.contains goal then
      pure (info.projectImports.getD m #[])
    else
      importsOf seen m
  let mut found := false
  for i in next do
    if ← reaches info seen known goal i then
      found := true
      break
  known.modify (·.insert m found)
  return found

/-- Loads as many of the built modules as can be loaded together. Where modules declare one
name (programs each with a `main`, or two libraries that cannot be used at once), only one of
them is kept, the one most of the project uses, and the modules of the project that use any of
the others are left out. Project modules that declare the name are all settled at once, so
that a project with many programs is not loaded again for each. -/
partial def importLoadable (built : Array Name) (keep : NameSet := {}) :
    IO (Environment × Array Name × Array String × Array (Name × Array Name × String)) := do
  let info ← readProjectInfo built
  let seen ← IO.mkRef info.allImports
  let rec go (without : NameSet) (said : Array String)
      (clashes : Array (Name × Array Name × String)) :
      IO (Environment × Array Name × Array String × Array (Name × Array Name × String)) := do
    let mods := loadable built info without
    let imports := mods.map fun m => ({ module := m, importAll := true } : Import)
    -- Each import clears the flag when it ends.
    unsafe enableInitializersExecution
    try
      return (← importModules imports {} (loadExts := true), mods, said, clashes)
    catch e =>
      let some (a, b, decl?) := clash? (toString e) | throw e
      let users (goal : Name) : IO (Array Name) := do
        let known ← IO.mkRef {}
        mods.filterM (reaches info seen known goal)
      -- The error names only two modules. Where both are in the project, every project module
      -- that declares the name takes part. A name not found as it is written (one with a
      -- number in it, say) leaves the two.
      let declarers := match decl? with
        | some decl =>
          if info.readable.contains a && info.readable.contains b then
            mods.filter fun m => (info.constNames.getD m #[]).contains decl
          else #[]
        | none => #[]
      let several : Bool := declarers.size ≥ 2
      let clashers := if several then declarers else #[b, a]
      -- Leaving out a module nothing in the project uses would change nothing.
      let mut ranked : Array (Name × Array Name) := #[]
      for m in clashers do
        let us ← users m
        unless us.isEmpty do ranked := ranked.push (m, us)
      let (kept, why, dropped) ← match ranked.toList with
        | [] => throw e
        -- Only one is used: it is the one in the way.
        | [(m, us)] =>
          let some other := clashers.find? (· != m) | throw e
          pure (other, "which the project does not use", #[(m, us)])
        | first :: rest =>
          -- One asked for with `--keep`, or used by one asked for, goes first.
          let asked := ranked.find? fun (m, us) => keep.contains m || us.any keep.contains
          let best := asked.getD (rest.foldl (fun x y => if y.2.size > x.2.size then y else x) first)
          let dropped := ranked.filter (·.1 != best.1)
          let why := if asked.isSome then "as asked with --keep"
            else if dropped.all (·.2.size < best.2.size) then "which more of the project uses"
            else "which no less of the project uses"
          pure (best.1, why, dropped)
      let drop := dropped.foldl (fun s (_, us) => us.foldl (·.insert ·) s) ({} : NameSet)
      let others := dropped.map (·.1)
      let what := match decl? with
        | some decl => s!"{decl}"
        | none => "one name"
      let note := match others.toList with
        | [other] =>
          s!"{drop.size} modules that use {other} are left out: it cannot be loaded together \
            with {kept}, {why} (both declare {what})"
        | _ =>
          s!"{clashers.size} modules declare {what}, and only one can be loaded: {kept} is \
            kept, {why}. {drop.size} modules that use the others are left out: \
            {others.extract 0 5}{if others.size > 5 then " ..." else ""}"
      let note := match others.toList with
        | [other] => s!"{note}; --keep {other} keeps its side instead"
        | _ => s!"{note}; --keep with one of them keeps its side instead"
      go (drop.toArray.foldl (·.insert ·) without) (said.push note) (clashes.push (kept, others, what))
  go {} #[] #[]

def load (keep : NameSet := {}) : IO Ctx := do
  let sysroot ← findSysroot
  initSearchPath sysroot
  let sysroot := (← IO.FS.realPath sysroot).toString
  let mut roots := #[]
  for dir in ← searchPathRef.get do
    let real ← try IO.FS.realPath dir catch _ => pure dir
    if (originOfPath sysroot real.toString).kind == "project" then
      roots := roots ++ (← modulesUnder dir)
  if roots.isEmpty then
    throw <| IO.userError
      "no built modules found: run `lake build` first, and run this script through `lake env`"
  roots := roots.qsort (·.toString < ·.toString)
  -- Lake leaves the built file of a module whose source is deleted: it is no longer part of
  -- the project. Where no source is found at all, the sources are elsewhere and all is kept.
  let srcPath ← getSrcSearchPath
  let current ← roots.filterM fun m => srcPath.anyM fun dir => (modToFilePath dir m "lean").pathExists
  if !current.isEmpty && current.size < roots.size then
    let stale := roots.filter (!current.contains ·)
    IO.eprintln s!"lean-atlas: {stale.size} built modules have no source file any more and are left \
      out: {stale.extract 0 5}{if stale.size > 5 then " ..." else ""}"
    roots := current
  let (env, loaded, said, clashes) ← importLoadable roots keep
  for note in said do IO.eprintln s!"lean-atlas: {note}"
  if loaded.size < roots.size then
    let missing := roots.filter (!loaded.contains ·)
    IO.eprintln s!"lean-atlas: {missing.size} of {roots.size} modules left out in all, these and any \
      not built: \
      {missing.extract 0 5}{if missing.size > 5 then " ..." else ""}"
  let mut origins := #[]
  let mut byRoot : Std.HashMap Name Origin := {}
  for mod in env.header.moduleNames do
    let origin ← match byRoot[mod.getRoot]? with
      | some o => pure o
      | none =>
        let o ← try
            let p ← IO.FS.realPath (← findOLean mod)
            pure (originOfPath sysroot p.toString)
          catch _ => pure { kind := "core" }
        byRoot := byRoot.insert mod.getRoot o
        pure o
    origins := origins.push origin
  let cwd := (← IO.FS.realPath (← IO.currentDir)).toString
  return { env, origins, srcPath, cwd, clashes,
           files := ← IO.mkRef {}, usedBy := ← IO.mkRef none }

/-! ## Finding what was asked for -/

def isProject (n : Name) : M Bool := do
  return (← moduleOf n).any (·.2.kind == "project")

/-- The module of a source file, by the source directory it is under. -/
def moduleOfFile (file : String) : M Name := do
  let real := (← IO.FS.realPath file).toString
  for dir in (← read).srcPath do
    let root := (← try IO.FS.realPath dir catch _ => pure dir).toString
    let root := if root.endsWith "/" then root else root ++ "/"
    if real.startsWith root && real.endsWith ".lean" then
      let rel := dropEndChars (dropChars real root.length) 5
      return (rel.splitOn "/").foldl (init := Name.anonymous) .str
  throw <| IO.userError s!"'{file}' is not a source file of this project"

/-- A declaration by name, or by the end of its name when one declaration of the project
ends so. -/
def findDecl (asked : String) : M Name := do
  let env := (← read).env
  if env.contains asked.toName then return asked.toName
  let ctx ← read
  let found := env.constants.map₁.fold (init := #[]) fun acc n _ =>
    let project := match env.getModuleIdxFor? n with
      | some idx => (ctx.origins[idx.toNat]?.map (·.kind)) == some "project"
      | none => false
    if project && owner env n == n &&
        (displayName n == asked || (displayName n).endsWith ("." ++ asked)) then acc.push n
    else acc
  match found with
  | #[n] => return n
  | #[] => throw <| IO.userError s!"no declaration named '{asked}'"
  | _ =>
    let names := (found.map displayName).qsort (· < ·)
    throw <| IO.userError
      s!"'{asked}' is the end of several names:\n  {"\n  ".intercalate names.toList}"

/-- A declaration asked as `File.lean:line`, as `Module.Name:line`, or by name. -/
def target (asked : String) : M Name := do
  match asked.splitOn ":" with
  | [place, line] =>
    let some line := line.toNat? | throw <| IO.userError s!"'{line}' is not a line number"
    let mod ← if place.endsWith ".lean" then moduleOfFile place else pure place.toName
    declAt mod line
  | _ => findDecl asked

/-! ## The report, as text -/

structure Style where
  color : Bool := false
  /-- Show what comes from Lean and from the packages the project depends on. -/
  all : Bool := false
  width : Nat := 100

def Style.paint (s : Style) (code : String) (t : String) : String :=
  if s.color then s!"\x1b[{code}m{t}\x1b[0m" else t
def Style.bold (s : Style) := s.paint "1"
def Style.dim (s : Style) := s.paint "2"
def Style.red (s : Style) := s.paint "1;31"
def Style.title (s : Style) := s.paint "1;36"

private def str (j : Json) (key : String) : String :=
  (j.getObjValAs? String key).toOption.getD ""

private def items (j : Json) (key : String) : Array Json :=
  (j.getObjValAs? (Array Json) key).toOption.getD #[]

/-- Where a declaration is, as `file:line` from the working directory. -/
def place (j : Json) : M String := do
  let file := str j "file"
  if file.isEmpty then return str j "module"
  let cwd := (← read).cwd ++ "/"
  let file := if file.startsWith cwd then dropChars file cwd.length else file
  match (j.getObjValAs? Nat "selectionLine").toOption with
  | some line => return s!"{file}:{line}"
  | none => return file

/-- Words set in lines no wider than the style allows. -/
def wrap (s : Style) (indent : String) (words : Array String) : String := Id.run do
  let mut lines := #[]
  let mut line := indent
  for w in words do
    if line.length > indent.length && line.length + w.length + 1 > s.width then
      lines := lines.push line
      line := indent
    line := if line.length == indent.length then line ++ w else line ++ " " ++ w
  if line.length > indent.length then lines := lines.push line
  return "\n".intercalate lines.toList

private def indented (indent : String) (text : String) : String :=
  indent ++ (text.replace "\n" ("\n" ++ indent))

/-- Constructors read as their types, each name once, in order. -/
private def typesOf (deps : Array Json) : Array String :=
  let names := deps.map fun d =>
    if str d "kind" == "constructor" || str d "kind" == "recursor" then
      (str d "name").toName.getPrefix.toString
    else str d "name"
  (names.qsort (· < ·)).foldl (init := #[]) fun acc n => if acc.back? == some n then acc else acc.push n

private def standardAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

def report (s : Style) (d : Json) : M String := do
  let mut out : Array String := #[]
  out := out.push s!"{s.dim (str d "kind")} {s.title (str d "name")}"
  out := out.push s!"  {s.dim (← place d)}"
  if let some doc := (d.getObjValAs? String "doc").toOption then
    out := out.push "" |>.push (indented "  " (trimText doc))
  -- The statement.
  let binders := items d "binders"
  let variables := binders.filter (str · "kind" != "hypothesis")
  let hypotheses := binders.filter (str · "kind" == "hypothesis")
  unless variables.isEmpty do
    out := out.push "" |>.push (s.bold "Variables")
    -- Neighbours of one type share a line.
    let mut groups : Array (Array String × String) := #[]
    for v in variables do
      let name := if str v "kind" == "instance" then s!"[{str v "name"}]" else str v "name"
      match groups.back? with
      | some (names, type) =>
        if type == str v "type" then groups := groups.pop.push (names.push name, type)
        else groups := groups.push (#[name], str v "type")
      | none => groups := groups.push (#[name], str v "type")
    for (names, type) in groups do
      out := out.push (indented "  " s!"{" ".intercalate names.toList} : {type}")
  unless hypotheses.isEmpty do
    out := out.push "" |>.push (s.bold "Hypotheses")
    for h in hypotheses do
      let anonymous := (h.getObjValAs? Bool "anonymous").toOption.getD false
      let label := if anonymous then "" else s!"{str h "name"} : "
      out := out.push (indented "  " s!"{label}{str h "type"}")
  out := out.push "" |>.push (s.bold "Conclusion") |>.push (indented "  " (str d "conclusion"))
  -- What it rests on.
  let axioms := (d.getObjValAs? (Array String) "axioms").toOption.getD #[]
  let native := axioms.filter fun a => (a.splitOn "._native.").length > 1
  let other := axioms.filter fun a =>
    !standardAxioms.contains a && !native.contains a && a != "sorryAx"
  out := out.push "" |>.push (s.bold "Rests on")
  if axioms.contains "sorryAx" then
    out := out.push ("  " ++ s.red "sorry: the proof, or something it uses, is incomplete")
  let standard := axioms.filter (standardAxioms.contains ·)
  out := out.push <|
    if axioms.isEmpty then "  no axioms"
    else if standard.isEmpty then "  none of Lean's standard axioms"
    else s!"  Lean's standard axioms: {", ".intercalate standard.toList}"
  unless other.isEmpty do
    out := out.push s!"  {other.size} further axioms:" |>.push (wrap s "    " other)
  unless native.isEmpty do
    let owners := native.map fun a => (a.splitOn "._native.").headD a
    let owners := (owners.qsort (· < ·)).foldl (init := #[]) fun acc n =>
      if acc.back? == some n then acc else acc.push n
    out := out.push s!"  {native.size} results of compiled code taken as axioms, in:"
      |>.push (wrap s "    " owners)
  -- What it mentions and uses.
  let part (title : String) (deps : Array Json) (listTheorems : Bool) :
      M (Array String) := do
    let project := deps.filter (str · "origin" == "project")
    let outside := deps.filter (str · "origin" != "project")
    let mut lines := #["", s.bold title ++ s.dim s!"  {project.size} in the project, {outside.size} outside"]
    let theorems := if listTheorems then project.filter (str · "kind" == "theorem") else #[]
    let rest := project.filter fun d => !(listTheorems && str d "kind" == "theorem")
    let width := theorems.foldl (init := 0) fun w t => max w (str t "name").length
    for t in theorems do
      let name := str t "name"
      lines := lines.push s!"  {name}{"".pushn ' ' (width - name.length)}  {s.dim (← place t)}"
    unless rest.isEmpty do
      if listTheorems && !theorems.isEmpty then lines := lines.push (s.dim "  definitions and types")
      lines := lines.push (wrap s "  " (typesOf rest))
    if s.all && !outside.isEmpty then
      lines := lines.push (s.dim "  outside the project") |>.push (wrap s "  " (typesOf outside))
    return lines
  out := out ++ (← part "Statement mentions" (items d "statementDeps") false)
  unless (items d "proofDeps").isEmpty do
    out := out ++ (← part "Proof uses" (items d "proofDeps") true)
  let usedBy := items d "usedBy"
  out := out.push "" |>.push (s.bold "Used by" ++ s.dim s!"  {usedBy.size} in the project")
  let width := usedBy.foldl (init := 0) fun w t => max w (str t "name").length
  for u in usedBy do
    let name := str u "name"
    out := out.push s!"  {name}{"".pushn ' ' (width - name.length)}  {s.dim (← place u)}"
  return "\n".intercalate out.toList

/-- The theorems of the project a declaration's proof uses, or with `up` those that use it. -/
def neighbours (up : Bool) (n : Name) : M (Array Name) := do
  let env := (← read).env
  let names ← if up then pure ((← usedByIndex).getD n {})
    else match env.find? n with
      | some ci => pure (resolve env n (usedConstants ci))
      | none => pure {}
  let theorems ← names.toArray.filterM fun m => do
    return (env.find? m).any (· matches .thmInfo _) && (← isProject m)
  return theorems.qsort fun a b => displayName a < displayName b

/-- The theorems below a declaration, or with `up` above it, to a depth. -/
partial def tree (s : Style) (up : Bool) (depth : Nat) (root : Name) : M String := do
  let seen ← IO.mkRef ({} : NameSet)
  let lines ← IO.mkRef #[s.title (displayName root) ++ "  " ++ s.dim (← place (← summary root))]
  let rec go (n : Name) (pre : String) (level : Nat) : M Unit := do
    let children ← neighbours up n
    if level ≥ depth then
      unless children.isEmpty do
        lines.modify (·.push (pre ++ s.dim s!"└─ … {children.size} more"))
      return
    for h : i in [0:children.size] do
      let c := children[i]
      let last := i + 1 == children.size
      let branch := if last then "└─ " else "├─ "
      if (← seen.get).contains c then
        lines.modify (·.push (pre ++ branch ++ s.dim (displayName c ++ "  (above)")))
      else
        seen.modify (·.insert c)
        lines.modify (·.push (pre ++ branch ++ displayName c))
        go c (pre ++ (if last then "   " else "│  ")) (level + 1)
  seen.modify (·.insert root)
  go root "" 0
  return "\n".intercalate (← lines.get).toList

/-- The length of the longest chain of declarations under one, by what each uses. -/
partial def depthUnder (uses : Std.HashMap Name (Array Name))
    (depths : IO.Ref (Std.HashMap Name Nat)) (n : Name) : IO Nat := do
  if let some d := (← depths.get)[n]? then return d
  depths.modify (·.insert n 0)
  let mut d := 0
  for m in uses.getD n #[] do
    d := max d ((← depthUnder uses depths m) + 1)
  depths.modify (·.insert n d)
  return d

/-- How many declarations are under one, by what each uses, through any number of others: the
size of all it rests on. -/
def coneSize (uses : Std.HashMap Name (Array Name)) (n : Name) : Nat := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := uses.getD n #[]
  repeat
    match todo.back? with
    | none => break
    | some m =>
      todo := todo.pop
      unless m == n || seen.contains m do
        seen := seen.insert m
        todo := todo ++ uses.getD m #[]
  return seen.size

/-! ## Commands -/

def answer (request : Json) : M Json := do
  let cmd ← IO.ofExcept (request.getObjValAs? String "cmd")
  let width := (request.getObjValAs? Nat "width").toOption.getD 100
  match cmd with
  | "show" => describe (← target (← IO.ofExcept (request.getObjValAs? String "target"))) width
  | "decl" => describe (← IO.ofExcept (request.getObjVal? "decl" >>= nameOfId)) width
  | "index" =>
    -- Every declaration written in the project.
    let ctx ← read
    let env := ctx.env
    let names := env.constants.map₁.fold (init := #[]) fun acc n _ =>
      let project := match env.getModuleIdxFor? n with
        | some idx => (ctx.origins[idx.toNat]?.map (·.kind)) == some "project"
        | none => false
      if project && !isDetail env n && !isTypeAux env n then acc.push n else acc
    let names ← names.filterM fun n => return (← rangeOf n).isSome
    let usedBy ← usedByIndex
    -- How long the longest chain of the project's declarations under each one is.
    let mut uses : Std.HashMap Name (Array Name) := {}
    for (used, users) in usedBy do
      for user in users do
        uses := uses.alter user fun l => some ((l.getD #[]).push used)
    let depths ← IO.mkRef ({} : Std.HashMap Name Nat)
    for n in names do discard <| depthUnder uses depths n
    let depths ← depths.get
    -- How many of the project's declarations are under each one nothing uses. This ranks the
    -- top-level results: it says how much each rests on, where the longest chain can be long
    -- for a small result.
    let cones : Std.HashMap Name Nat := names.foldl (init := {}) fun acc n =>
      if (usedBy.getD n {}).isEmpty then acc.insert n (coneSize uses n) else acc
    (Json.arr <$> ·) <| (names.qsort fun a b => displayName a < displayName b).mapM fun n => do
      let uses := match env.find? n with
        | some ci => resolve env n (usedConstants ci)
        | none => {}
      let compiled : Json := match (env.find? n).bind (compiledBy env) with
        | some tactic => Json.str tactic
        | none => Json.null
      return (← summary n).mergeObj <| Json.mkObj [
        ("users", ((usedBy.getD n {}).toArray.size : Nat)),
        ("depth", depths.getD n 0),
        ("cone", cones.getD n 0),
        ("sorryHere", uses.contains ``sorryAx),
        ("compiled", compiled)]
  | "clashes" =>
    return Json.arr <| (← read).clashes.map fun (kept, others, what) => Json.mkObj [
      ("kept", toJson kept), ("others", toJson others), ("name", Json.str what)]
  | "list" =>
    let asked ← IO.ofExcept (request.getObjValAs? String "module")
    let mod ← if asked.endsWith ".lean" then moduleOfFile asked else pure asked.toName
    return Json.arr (← (← declsOfModule mod).mapM fun (n, _) => summary n)
  | _ => throw <| IO.userError s!"unknown command '{cmd}'"

def reply (line : String) : M Json := do
  match Json.parse line with
  | .error e => return Json.mkObj [("error", e)]
  | .ok request =>
    let id := (request.getObjVal? "id").toOption.getD Json.null
    try
      return Json.mkObj [("id", id), ("result", ← answer request)]
    catch e =>
      return Json.mkObj [("id", id), ("error", toString e)]

def serve : M Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  stdout.putStrLn (Json.mkObj [("ready", true)]).compress
  stdout.flush
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    if line.all Char.isWhitespace then continue
    stdout.putStrLn (← reply line).compress
    stdout.flush

def usage : String :=
  "usage: lean-atlas [options] <command>

  show <target>    a declaration: its statement, what it rests on, what uses it
  tree <target>    the theorems of the project its proof uses, and theirs
  list <file>      the declarations of a file or module
  serve            answer requests on standard input, one JSON object per line

A target is File.lean:line, Module.Name:line, a name, or the end of a name.

  --keep <module>  where modules cannot be loaded together, keep the side of this one: a module
                   that clashes, or one that uses it (may be given more than once)
  --json           the answer as JSON
  --all            also list what comes from outside the project
  --up             tree: the theorems that use it, not those it uses
  --depth <n>      tree: how far to go (2)
  --color          colours in the output"

def run (args : List String) : M UInt32 := do
  let flag (f : String) := args.contains f
  let depth := match args.dropWhile (· != "--depth") with
    | _ :: n :: _ => n.toNat?.getD 2
    | _ => 2
  let style : Style := { color := flag "--color", all := flag "--all" }
  let rec words : List String → List String
    | "--depth" :: _ :: rest => words rest
    | "--keep" :: _ :: rest => words rest
    | w :: rest => if w.startsWith "--" then words rest else w :: words rest
    | [] => []
  match words args with
  | ["serve"] => serve; return (0 : UInt32)
  | ["show", asked] | [asked] =>
    let d ← describe (← target asked)
    if flag "--json" then IO.println d.pretty else IO.println (← report style d)
    return (0 : UInt32)
  | ["tree", asked] =>
    IO.println (← tree style (flag "--up") depth (← target asked))
    return (0 : UInt32)
  | ["list", asked] =>
    let mod ← if asked.endsWith ".lean" then moduleOfFile asked else pure asked.toName
    let decls ← (← declsOfModule mod).mapM fun (n, _) => summary n
    if flag "--json" then IO.println (Json.arr decls).pretty
    else for d in decls do
      IO.println s!"{(d.getObjValAs? Nat "selectionLine").toOption.getD 0}\t{str d "kind"}\t{str d "name"}"
    return (0 : UInt32)
  | _ => IO.eprintln usage; return (2 : UInt32)

end Atlas

def main (args : List String) : IO UInt32 := do
  if args.isEmpty || args.contains "--help" then
    IO.println Atlas.usage
    return (0 : UInt32)
  try
    -- The modules after each `--keep`.
    let rec kept : List String → List Name
      | "--keep" :: m :: rest => m.toName :: kept rest
      | _ :: rest => kept rest
      | [] => []
    Atlas.run args |>.run (← Atlas.load ((kept args).foldl (·.insert ·) {}))
  catch e =>
    IO.eprintln s!"lean-atlas: {e}"
    return (1 : UInt32)
