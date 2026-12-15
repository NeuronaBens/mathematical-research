"""Local verification entry point. Python 3.12. Run from any directory."""
from pathlib import Path
import argparse
from hashlib import sha256
import subprocess
import sys
import os
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
CHECKS = ROOT / 'checks'
QUICK = ['Checks.py', 'check_pairs.py', 'Mixtures.py', 'Control.py', 'II/Separacion.py', 'IV/Certificate.py',
         'VI/small.py', 'VI/verify.py']
MORE = ['DirectedScan.py', 'VI/full_check.py', 'VII/Verify.py', 'VII/Audit.py',
        'VII/Cycle.py --test', 'VII/Clock.py --test']


def sums():
    count = 0
    for line in (ROOT / 'SHA256SUMS').read_text('utf8').splitlines():
        expected, path = line.split('  ', 1)
        target = (ROOT / path).resolve()
        if not target.is_relative_to(ROOT) or sha256(target.read_bytes()).hexdigest() != expected:
            raise ValueError(f'File does not match the manifest: {path}')
        count += 1
    if not count:
        raise ValueError("Empty manifest")
    print(f'Matched {count} file digests.', flush=True)


def launch(command, cwd):
    result = subprocess.run(command, cwd=cwd, check=False)
    if result.returncode:
        raise SystemExit(f'Check failed with status {result.returncode}: {command[-1]}')


def python_checks(full):
    if sys.flags.optimize or os.getenv('PYTHONOPTIMIZE') not in (None, '', '0'):
        raise SystemExit("Run without Python optimization.")
    print(f'Python {sys.version.split()[0]}', flush=True)
    if full:
        from importlib.metadata import version
        for mod in ('numpy', 'numba', 'llvmlite'):
            print(f'{mod} {version(mod)}', flush=True)
    for x, y in [('orbits.txt','orbits.txt'), ('small.py','Small15.py')]:
        if (CHECKS/'VI'/x).read_bytes() != (CHECKS/'VII'/y).read_bytes():
            raise ValueError(f'Inconsistent copies of {x} between VI and VII.')
    tests = QUICK + (MORE if full else [])
    for test in tests:
        item, *args = test.split()
        script = CHECKS / item
        print(f'\n=== {test} ===', flush=True)
        launch([sys.executable, '-B', '-u', '-X', 'utf8', script.name, *args], script.parent)
    print(f'\nPassed {len(tests)} Python checks.', flush=True)


def pdfs():
    for paper in (
        'rigidity-of-product-markov-chains',
        'noise-stability-under-bijective-recoding',
        'permutations-of-the-boolean-cube',
    ):
        with TemporaryDirectory() as tmp:
            source = Path(tmp) / f'{paper}.tex'
            source.write_bytes((ROOT / 'papers' / source.name).read_bytes())
            for _ in range(3):
                launch(['pdflatex', '-no-shell-escape', '-halt-on-error',
                        '-interaction=nonstopmode', '-file-line-error', source.name], tmp)
            log = source.with_suffix('.log').read_text('utf8', errors='replace')
            for marker in ('undefined references', 'undefined citations', 'multiply defined',
                           'Overfull ', 'Rerun to get', 'Missing character:'):
                if marker in log:
                    raise SystemExit(f'{paper} needs attention: {marker}')
            dest = ROOT / 'build'
            dest.mkdir(exist_ok=True)
            (dest / f'{paper}.pdf').write_bytes(source.with_suffix('.pdf').read_bytes())
            print(f'Rebuilt {paper} in build/', flush=True)


def lean_local(mathlib, compiler):
    """Compile project sources from scratch against an existing Mathlib build."""
    import shutil
    import tomllib
    import re
    from concurrent.futures import ThreadPoolExecutor
    project = ROOT / 'lean'
    cfg = tomllib.loads((project / 'lakefile.toml').read_text('utf-8'))
    revision = cfg['require'][0]['rev']
    modules = cfg['defaultTargets']
    if set(modules) != {p.stem for p in project.glob('*.lean')}:
        raise ValueError('The Lake target list must cover all project modules.')
    checkout = mathlib.resolve()
    actual = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=checkout,
                                     encoding='utf-8').strip()
    if actual != revision:
        raise ValueError(f'Mathlib revision mismatch. Expected {revision}, got {actual}')
    print('Mathlib HEAD', actual, flush=True)
    compiler = str(Path(compiler).resolve()) if Path(compiler).is_file() else compiler
    version = subprocess.check_output([compiler,'--version'],cwd=project,encoding='utf-8')
    print(version.strip(), flush=True)
    if not re.search(r'\bversion 4\.19\.0\b', version):
        raise ValueError('Expected Lean 4.19.0')
    with TemporaryDirectory() as tmp:
        folder = Path(tmp).resolve()
        for src in project.glob('*.lean'):
            shutil.copyfile(src, folder/src.name)
        shutil.copyfile(project/'lean-toolchain', folder/'lean-toolchain')
        packages = [checkout] + sorted((checkout/'.lake/packages').iterdir())
        paths = [p/'.lake/build/lib/lean' for p in packages]
        env = os.environ.copy()
        env['LEAN_PATH'] = os.pathsep.join(map(str, [folder]+[p for p in paths if p.is_dir()]))
        def group(names):
            lines = []
            for name in names:
                result = subprocess.run(
                    [compiler, '-j', '4', '-o', name+'.olean', name+'.lean'],
                    cwd=folder, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                    encoding='utf-8')
                if result.returncode or 'sorryAx' in result.stdout:
                    raise RuntimeError(f'{name} failed.\n{result.stdout}')
                lines.append(f'=== {name} ===\n{result.stdout}{name} checked\n')
            return ''.join(lines)
        chains = [['FromSources','AuditV6','Twins','TwoFifths'],
                  ['Fourth','Majority','Sixth','Seventh'],
                  ['SharpRow','Exclusion','Bounds','Bridges']]
        if sorted(sum(chains,[])) != sorted(modules):
            raise ValueError('Check compiler module list')
        with ThreadPoolExecutor(max_workers=3) as pool:
            for report in pool.map(group, chains):
                print(report,end='',flush=True)
        print('Passed',len(modules),'Lean modules.')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mode', nargs='?', choices=['hashes','quick','full','papers','lean'],
                    default='quick')
    ap.add_argument('--mathlib',type=Path,help='existing Mathlib checkout for a local Lean build')
    ap.add_argument('--compiler',default='lean',help='compiler for --mathlib')
    args = ap.parse_args()
    if args.mathlib is not None and args.mode!='lean':
        ap.error('--mathlib requires lean mode')
    if args.mathlib is not None:
        return lean_local(args.mathlib, args.compiler)
    if args.mode == 'hashes':
        sums()
    elif args.mode == 'papers':
        pdfs()
    elif args.mode == 'lean':
        launch(['lake','build'], ROOT/'lean')
    else:
        python_checks(args.mode == 'full')


if __name__ == '__main__':
    main()
