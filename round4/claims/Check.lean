import Std

/-!
Adversarial replay of the native Splendida Order documents.
Execute from round4 with Lean 4.19. The only child is the named receiver.
No statement is inferred from evidence. Mutations travel only over stdin.
-/

namespace Echo.OrderTests

def proofs : List String :=
  ["charge", "power", "moments", "involution", "trace", "edge", "launch",
   "distance", "minimum", "total", "rival-power", "rival-involution", "rival-moments"]

/-- For each refutation, a decoy point that meets the premises AND the goal. -/
def negatives : List (String × String) :=
  [("false-sign", "1 1"),
   ("false-power", "0 0 0 0 0 0 0"),
   ("false-charge", "3 0 0 0 0 0 1"),
   ("false-moments", "1 1 1 -2 1 1")]

def checkOutput (reason : String) (r : IO.Process.Output) (code : UInt32)
    (verdict : String) : IO Unit := do
  let lines := (r.stdout ++ "\n" ++ r.stderr).trim.splitOn "\n"
  let last := lines.getLast?.getD ""
  unless r.exitCode == code && last.startsWith verdict do
    throw <| IO.userError s!"{reason} expected {code} {verdict}, received {r.exitCode}\n{r.stdout}{r.stderr}"

def fault (tool stmt evidence name why : String) : IO Unit := do
  let child ← IO.Process.spawn {
    cmd := tool, args := #["check", stmt, "-"],
    stdin := .piped, stdout := .piped, stderr := .piped
  }
  let (pipe, reader) ← child.takeStdin
  pipe.write evidence.toUTF8
  pipe.flush
  let out ← IO.asTask reader.stdout.readToEnd Task.Priority.dedicated
  let stderr ← reader.stderr.readToEnd
  let exitCode ← reader.wait
  let stdout ← IO.ofExcept out.get
  checkOutput name {stdout, stderr, exitCode} 1 s!"REJECTED  {why}"

def replay (tool name : String) (decoy : Option String) : IO Unit := do
  let stmt := s!"claims/{name}.spo1"
  let evidence := s!"claims/{name}.spe1"
  let clean ← IO.Process.output { cmd := tool, args := #["check", stmt, evidence] }
  let result := if decoy.isSome then "REFUTED" else "PROVED"
  checkOutput name clean (if decoy.isSome then 2 else 0) (result ++ "  domain=Reals ")
  let ev ← IO.FS.readFile evidence
  fault tool stmt (ev.replace "SPO1 R " "SPO1 Z ") name "Binding"
  let (bad, reason) ← match decoy with
    | some point => do
      let claim ← IO.FS.readFile stmt
      pure (s!"SPX1\n{claim}at {point}\n", "Counterexample")
    | none => do
      let claim ← IO.FS.readFile stmt
      if (claim.splitOn "goal eq ").length > 1 then
        let reason := if (claim.splitOn "\neq ").length > 1 then "Identity" else "Syntax"
        pure (ev ++ "ideal 0 1\n", reason)
      else pure (ev ++ "term 1\n", "Identity")
  fault tool stmt bad name reason
  IO.println s!"{name}  {result}  rejected Binding + {reason}"

end Echo.OrderTests

open Echo.OrderTests

def main (args : List String) : IO Unit := do
  let [tool] := args
    | throw <| IO.userError "usage from round4: lean --run claims/Check.lean PATH_TO_SPLENDIDA_ORDER"
  for name in proofs do replay tool name none
  for (name, point) in negatives do replay tool name (some point)
  IO.println s!"{proofs.length} proved, {negatives.length} refuted, {2*(proofs.length+negatives.length)} corruptions rejected"
