"""Executable controls for the short verifier. The single replay is verify.py."""
from pathlib import Path

# Small, executable checks of the wiring and adapter semantics. The
# astronomical asymptotic padding in the paper is deliberately absent.
CONTROL_SOURCE = r"""
import OmEmit
import OmAssignments
open Om ListSearch
def allM (n : ℕ) := vectors [false,true] n
def tableRead (k : Word 4) (x : Word 1) (i : Fin 2) : Bool :=
  k (finProdFinEquiv ((rankWord 1) x, i))
def tableFold (k : Word 8) (x : Word 1) (z : Word 2) : Bool :=
  k (rankWord 3 (Fin.append x z))
def tOk (b : Word 4) (c : Word 8) (x : Word 1) : Bool :=
  let f := tableRead b
  let g := tableFold c
  let expected := g x (f x)
  let o := prefixPort f g
  let p := panelCPU 1 2
  (execute silent o p x == expected) && (ev silent o (compileEngine p) x 0 == expected)
#eval ((allM 4).length * (allM 8).length * (allM 1).length,
  (allM 4).all fun b => (allM 8).all fun c => (allM 1).all fun x => tOk b c x)
def stress (n r : ℕ) (x : Word n) (v : Word r) :=
  let parity := fun s : StreamB => s.foldl (fun u t => u != t) false
  let f := fun w : Word n => fun i => (parity (List.ofFn w)) != v i
  let g := fun w : Word n => fun z : Word r => parity (List.ofFn w ++ List.ofFn z)
  let o := prefixPort f g
  let p := panelCPU n r
  let y := g x (f x)
  (execute silent o p x == y) && (ev silent o (compileEngine p) x 0 == y)
#eval (List.range 6).all fun n => (List.range 6).all fun r =>
  (allM n).all fun x => (allM r).all fun v => stress n r x v
def wProbe (x : Word 1) :=
  let p := panelCPU (1+1) 2
  let h : 1 ≤ 2 := by decide
  let code := (Prints.trialCode (Prints.run (e := 1) (n := 1) asWritten p) h 0 (fun _ => false)).plan
  let s := Writer.script code
  let ref := encodeNet (trialNet h (compileEngine (specialize (n := 1) p x)) 0 (fun _ => false))
  (ref.length,s.length,Writer.output s (Writer.tape x) (2*s.length) == ref)
#eval (allM 1).map wProbe
"""
CONTROL_EXPECTED = """(8192, true)
true
[(7534, 15068, true), (7534, 15068, true)]"""


def wiring_checks(build, run):
    control = build / 'UniformChecks.lean'
    control.write_text(CONTROL_SOURCE, encoding='utf8')
    result = run(control)
    if result != CONTROL_EXPECTED:
        raise ValueError(result)
    print("Register and circuit results agree on 8192 table cases, 3969 width cases and two printed descriptions.")


if __name__ == "__main__":
    import runpy
    import sys
    parent = Path(__file__).resolve().parent.parent
    sys.path.insert(0, str(parent))
    runpy.run_path(str(parent / "verify.py"), run_name="__main__")
