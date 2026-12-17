"""Rebuild the two-valued omission development with Lean 4.12.0."""
import argparse
import json
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

AUDIT = """run_cmd do
  let env ← getEnv
  let mut closure : CollectAxioms.State := {}
  let mut total := 0
  let mut compiled := 0
  let mods : Array String := @MODULES@
  for md in mods do
    let some idx := env.getModuleIdx? md.toName | throwError "missing {md}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "missing {md}"
    for n in data.constNames do
      let some ci := env.find? n | throwError "missing {n}"
      match ci with
      | .axiomInfo _ =>
        if !ci.isUnsafe then throwError "local assumption {n}"
        compiled := compiled + 1
      | .thmInfo _ =>
        let (_, next) := ((CollectAxioms.collect n).run env).run closure
        closure := next
        total := total + 1
      | _ => pure ()
  IO.println ("Compiler-only unsafe placeholders outside proofs " ++ toString compiled)
  IO.println ("Theorem declarations including generated ones " ++ toString total)
  IO.println ("Transitive axioms " ++ (toJson (closure.axioms.toList.map Name.toString)).compress)
"""

HERE = Path(__file__).resolve().parent
OUT = HERE.parent
ROOT = OUT.parent
DIRS = (HERE / 'formal', HERE / 'analysis', OUT / 'sat-nesting-review', OUT / 'sat-comparability',
        OUT / 'sat-comparability-review')
def path(name):
    return next(d / (name+'.lean') for d in DIRS if (d/(name+'.lean')).is_file())

def run(build, args):
    build.mkdir(exist_ok=True)
    lib = args.mathlib.resolve() / '.lake'
    deps = [build, lib/'build/lib'] + [p/'.lake/build/lib' for p in sorted((lib/'packages').iterdir())]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,deps)), LEAN_NUM_THREADS="2")
    def check(*cmd):
        p = subprocess.run([str(args.lean.resolve()), *map(str,cmd)],cwd=build,env=env,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        out = p.stdout.decode("utf8","replace").strip().replace(str(ROOT)+os.sep,'')
        if p.returncode or (not args.dev and ('sorryAx' in out or 'warning:' in out)):
            raise ValueError(out or str(p.returncode))
        return out
    version = check('--version')
    if 'version 4.12.0,' not in version:
        raise ValueError(version)
    print(version,flush=True)
    names = args.dev or sorted(f.stem for d in DIRS[:2] for f in d.glob("Om*.lean"))
    def compile_one(name, deps=()):
        for dep in deps:
            if not dep.result()[0]:
                return False, "Dependency failed before "+name
        f = path(name)
        try:
            msg = check('-s','65536','--root='+str(f.parent), '-o',build/(name+'.olean'), f)
            return True,msg or 'Compiled '+name
        except ValueError as e:
            return False,str(e)
    if args.dev:
        with ThreadPoolExecutor(4) as pool:
            for ok,msg in pool.map(compile_one,names):
                print(msg,flush=True)
                if not ok:
                    raise SystemExit(1)
        return
    seen = {}
    def visit(name):
        if name in seen:
            return
        src = path(name).read_text(encoding='utf8')
        for imp in re.findall(r'^import (\S+)',src,re.M):
            if not imp.startswith("Mathlib."):
                visit(imp)
        seen[name] = src
    for n in names:
        visit(n)
    if not {"OmCore","OmHistory","OmCompiler","OmReliability","OmBlackBox",
            "OmWitness","OmWorlds","OmHierarchy","OmEight","OmShortSearch",
            "OmSudan","OmEliminate","OmRootTree","OmRandomSearch","OmMulti","OmDiagonal",
            "OmRoute","OmAdvice","OmMemo","OmTranslations","OmWire","OmDescriptions",
            "OmTally","OmCensusNet","OmLayer","OmReached","OmComposed","OmCoordinates",
            "OmParity","OmLinear","OmChecks","OmBuilt","OmPrices","OmFinite","OmAssignments",
            "OmMeter","OmFind","OmEffective","OmRealGates","OmInteger","OmQuantum",
            "OmCircuitCode","OmPrograms","OmSeparation",
            "OmSchedule","OmExecution","OmSteps","OmClocked","OmDigits","OmRootOrder","OmLabels",
            "OmUniform","OmEmit","OmRaw","OmCausal","OmAssembly","OmPanel","OmTickets"} <= seen.keys():
        raise ValueError("Missing a required theorem module")
    replay = args.replay.resolve()
    pinned = {f:f.read_bytes() for f in (Path(__file__),replay,HERE/'analysis/replay.py')}
    for n in seen:
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b",seen[n]):
            raise ValueError(n)
    # visit() gave a topological order. Build independent inputs in parallel.
    # Emit the transcript in the same order for every worker count.
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        tasks = {}
        for n in seen:
            deps = [tasks[x] for x in re.findall(r'^import (\S+)',seen[n],re.M)
                    if not x.startswith('Mathlib.')]
            tasks[n] = pool.submit(compile_one,n,deps)
        for task in tasks.values():
            ok,msg = task.result()
            print(msg,flush=True)
            if not ok:
                raise SystemExit(1)
    keys = []
    for n,src in seen.items():
        if n.startswith('Om'):
            for m in re.finditer(r'^(?:theorem|lemma) ([\w.]+)',src,re.M):
                ns = 'Writer.' if n == 'OmBitWriter' and m.start() < src.index('end Writer') else ''
                keys.append('Om.'+ns+m[1])
    test = build/'Audit.lean'
    defs = ['Accepts','Legal','query','batch','Test','allowed','predList','decode','freshGroup',
            'Fits','search','fromHistory','width','Net','inlineCalls','cost','Poly','fails',
            'elim','interpolate','descend','rr','nodes','candidates','Short','interp','quantify',
            'testBlock','countBlock','decodeBlock','groupPlan','program','brute','legalFor',
            'plug','nested','nestedWitness','plural','runs','covered','randomScan','BitPort',
            'RoundQ','qrun','Description','TestQ','boundedQ','ClockQ','sparse','lose','certify','budget',
            'cache','route','unroll','accuracy','tapeLength','boosted',
            'encodeNet','parseB','decodeNet','descCap','expandedCap','Service','implements','violates',
            'tallyTest','acceptNet','submitNet','Layer','realizes','compiledAnswers','stays','compiles',
            'compiledScan','blockBits','linNet','hashNet','cellNet','checkNet','instanceNet','capacity',
            'trialNet','reaches','runNet','rawBudget','nextSize','strongLoss','allD','allP','validD',
            'assignments','accurate','vote','findPage','jump','diagonalTape','diagonalMenu','RealGate',
            'integerStep','pathVector','scaledVote','CircuitQ','semantics','inClock','measureQ','timed',
            'readCircuit','readProgram','roster','fixedTape','fixedMenu','generatedQ','succeedsQ',
            'visits','countWork','groupStep','scheduleWork','totalWork','bill','insideBill','nestedFee',
            'decisionBill','prefixBill','envelope','Update','busValue','Engine','execute','compileEngine',
            'engineCost','buildShort','ticking','scheduled',
            'orderedSites','label','rootList','packed','tile','guessRank','weightResult','inspectResult',
            'unfoldTicket','finishPanel','digitBook','lowWires','TableInput','dispatchRaw','legalStack',
            'uniformTest','verifierNet','generate','installSeven']
    test.write_text(''.join('import '+n+'\n' for n in names)+
                    'import Lean\nopen Lean Elab Command\nset_option maxHeartbeats 0\n'+
                    'set_option pp.proofs false\n'+''.join(f'#print Om.{n}\n' for n in defs)+
                    AUDIT.replace('@MODULES@','#'+json.dumps(list(seen)))+
                    ''.join(f'#check @{k}\n#print axioms {k}\n' for k in keys),encoding='utf8')
    out = check('-s','65536',test)
    print(out,flush=True)
    axioms = json.loads(re.search(r"^Transitive axioms (.+)$",out,re.M)[1])
    if not set(axioms) <= {'propext','Classical.choice','Quot.sound'}:
        raise ValueError(axioms)
    total = int(re.search(r"^Theorem declarations including generated ones (\d+)",out,re.M)[1])
    for k in keys:
        if f"'{k}' does not depend on any axioms" in out:
            continue
        m = re.search(r"'"+re.escape(k)+r"' depends on axioms: \[([^\]]*)\]",out)
        if not m or set(m.group(1).split(', ')) - {'propext','Classical.choice','Quot.sound'}:
            raise ValueError(k)
    from analysis.replay import wiring_checks
    wiring_checks(build, lambda f: check('-s','65536',f))
    print(f"Inventory {total}, {len(seen)}, {len(keys)}",flush=True)
    result = check('-s','65536','--run',replay,*seen)
    if (total,len(seen),len(keys)) != (1932,115,592):
        raise ValueError(f"Inventory differs from edition. Observed {total}, {len(seen)}, {len(keys)}")
    if result != f"Kernel replay passed for {total} theorems from {len(seen)} local modules.":
        raise ValueError(result)
    if any(path(n).read_text(encoding='utf8') != s for n,s in seen.items()) or any(
            f.read_bytes() != v for f,v in pinned.items()):
        raise ValueError("Source changed during replay")
    print(result)
    print(f"Printed signatures and checked axioms of {len(keys)} named omission lemmas and theorems.")
    print("Nested search, encoded census circuits and a fixed oracle separation for generated quantum circuits. "
          "No claim of end-to-end polynomial machine time in Lean.")
if __name__ == '__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--dev',nargs='+',help="compile specific modules into the local development cache only")
    ap.add_argument('--jobs',type=int,default=2,help='parallel workers for a clean build')
    ap.add_argument('--lean',type=Path,default=ROOT/'work/lean-4.12.0-windows/bin/lean.exe')
    ap.add_argument('--mathlib',type=Path,default=ROOT/'work/m')
    ap.add_argument('--build',type=Path,help='retain clean objects for the research inventory')
    ap.add_argument('--replay',type=Path,default=(HERE/'Replay.lean' if (HERE/'Replay.lean').exists()
                                                    else OUT/'carry-scaling-audit/Replay.lean'))
    a=ap.parse_args()
    if a.dev:
        run(ROOT/'work/omission_build',a)
    elif a.build:
        a.build.mkdir(exist_ok=True,parents=True)
        if any(a.build.iterdir()):
            raise ValueError('Use an empty directory for --build')
        run(a.build.resolve(),a)
    else:
        with TemporaryDirectory() as tmp:
            run(Path(tmp),a)
