"""Run the archived counterexample certificates, without network access.

Python 3.11+, python-flint, numpy and sympy are required. On Windows PowerShell
also reruns the two independent C# enumerations. Results go to validation.json.
"""
from pathlib import Path
import importlib.metadata
import json
import platform
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
jobs = [
    ('Bessel complete at 128 and 256 bits', 'bessel/verify_bessel.py'),
    ('Bessel independent enumeration', 'bessel/verify_bessel_arb.py'),
    ('Bessel minimal contradiction', 'bessel/minimal_bessel_certificate.py'),
    ('A255401 exact divisors', 'A255401/verify.py'),
    ('A260577 segmented factorization', 'A260577/verify260577.py'),
    ('A322859 polynomial factorization', 'A322859/verify322859.py'),
    ('A373650 finite group arithmetic', 'A373650/verify.py'),
    ('A375522 modular certificate', 'A375522/verify_A375522.py'),
    ('A375522 independent modular certificate', 'A375522/verify375522_independent.py'),
    ('A375522 recursive modular certificate', 'A375522/verify375522_recursive.py'),
    ('A263427 segmented prime count', 'A263427/verify_A263427.py'),
    ('A263427 full independent sieve', 'A263427/verify263427_independent.py'),
    ('A263427 independent SymPy prime count', 'A263427/verify263427_sympy.py'),
]
commands = [(name, [sys.executable, str(ROOT/path)]) for name,path in jobs]
additional = [
    ('A386539 exact ellipse certificate', [sys.executable, str(ROOT/'A386539/verify_ellipse.py')]),
    ('A386539 independent convex hull certificate', [sys.executable, str(ROOT/'A386539/verify_independent.py')]),
    ('A229140 exact lattice enumeration', ['node', str(ROOT/'A229140/verify_enumeration.mjs')]),
    ('A229140 independent BigInt reconstruction', ['node', str(ROOT/'A229140/verify_independent.cjs')]),
    ('A229140 reconstruction and OEIS prefix', ['node', str(ROOT/'A229140/verify_with_source.cjs')]),
    ('A375522 independent BigInt certificate', ['node', str(ROOT/'A375522/verify_a375522.mjs')]),
    ('A086551 complete minimality check', [sys.executable, str(ROOT/'A086551/verify_a086551.py'), '--exhaustive']),
    ('A386538 radius seven', [sys.executable, str(ROOT/'A386538/radius7/verify_a386538.py')]),
    ('A386538 radius twelve', [sys.executable, str(ROOT/'A386538/radius12/verify.py')]),
    ('A255401 additional prime factors', [sys.executable, str(ROOT/'A255401/verify_fresh_witnesses.py')]),
    ('A255401 two independent divisor enumerations', ['node', str(ROOT/'A255401/VerifyPopcount.mjs')]),
]
commands.extend(additional)
ps = shutil.which('pwsh') or shutil.which('powershell')
if ps:
    commands += [
        ('A260577 independent linear sieve', [ps, '-NoProfile', '-File', str(ROOT/'A260577/verify_a260577_linear.ps1')]),
        ('A322859 independent combinatorial enumeration', [ps, '-NoProfile', '-File', str(ROOT/'A322859/Count322859.ps1')]),
    ]

report = dict(python=sys.version, platform=platform.platform(),
              packages={p:importlib.metadata.version(p) for p in ('python-flint','numpy','sympy')},
              powershell_available=bool(ps), checks=[])
for name,command in commands:
    print('Running', name, flush=True)
    started=time.perf_counter()
    done=subprocess.run(command,cwd=ROOT,capture_output=True,text=True,encoding='utf-8',errors='replace')
    report['checks'].append(dict(name=name,returncode=done.returncode,
        seconds=round(time.perf_counter()-started,3),stdout=done.stdout,stderr=done.stderr))
    if done.returncode:
        (ROOT/'validation.json').write_text(json.dumps(report,indent=2),encoding='utf-8')
        print(done.stdout,done.stderr)
        raise SystemExit('Verification failed '+name)
    print('Passed',name,flush=True)
report['all_passed']=True
(ROOT/'validation.json').write_text(json.dumps(report,indent=2),encoding='utf-8')
print('All',len(commands),'checks passed',flush=True)
