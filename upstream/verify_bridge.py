"""Verify the height adapters, the factorial bridge or the Jacobi obstruction.

Run from DoubleFactorialProduct. Set HICKERSON_VENDOR as in the upstream
bootstrap instructions. In adapters-only mode no final theorem is imported.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
proof = root.parent / 'hickerson-lean' / 'proof'
formal = proof / 'formal'
cache = root / '.lake' / 'hick'
lib = root / '.lake' / 'build' / 'lib' / 'lean'


def run(cmd, cwd, env=None):
    print('Checking', *map(str, cmd), flush=True)
    subprocess.run(cmd, cwd=cwd, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--adapters-only', action='store_true')
    mode.add_argument('--jacobi-only', action='store_true',
                      help='Check the character and norm arguments without any spectral estimate.')
    mode.add_argument('--pair-only', action='store_true',
                      help='Link just the analytic proof, without the factorial enumeration.')
    parser.add_argument('--level-table', type=Path, help="Specialize to rows 199 and 200 of Ju's level.inc.")
    parser.add_argument('--jobs', type=int, default=2)
    args = parser.parse_args()
    if not __debug__ or args.jobs < 1:
        parser.error('Use Python without -O and a positive number of jobs.')
    if args.jacobi_only and args.level_table:
        parser.error('The Jacobi argument has no fee table.')
    targets = ['OddPell', 'OddNorm', 'OddEscape', 'OddMoving', 'OddRadical'] if args.jacobi_only else ['CertifiedSolutions', 'JuCheck']
    run(['lake', 'build', *targets], root)
    if (cache / 'ml').is_dir():
        os.environ.setdefault('HICKERSON_VENDOR', str(cache))
    prefix = subprocess.check_output(['lake', 'env', 'lean', '--print-prefix'],
                                     cwd=root, text=True).strip()
    os.environ.setdefault('HICKERSON_LEAN_BIN', str(Path(prefix) / 'bin'))
    py = [sys.executable, '-B', '-X', 'utf8', '-u']
    verify = [*py, 'formal/verify.py', '--jobs', str(args.jobs)]
    if args.jacobi_only:
        run([*verify, '--sources'], proof)
        modules = ['Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol', 'Mathlib.Data.Nat.Squarefree']
        ml = Path(os.environ.get('HICKERSON_VENDOR', proof / 'tmp' / 'lean-install')) / 'ml'
        objects = ml / '.lake/build/lib/lean'
        missing = [m for m in modules if not (objects / (m.replace('.', '/') + '.olean')).is_file()]
        if missing:
            run(['lake', 'build', *missing], ml)
    elif args.pair_only:
        run([*verify, '--sources'], proof)
        run([*py, 'formal/build_upstream.py', '-j', str(args.jobs)], proof)
        run([*py, 'formal/check34.py', 'Hickerson.External', 'Hickerson.PointGlobal'], proof)
    elif args.adapters_only:
        run([*verify, '--sources'], proof)
        run([*py, 'formal/check34.py', 'Hickerson.Conclusions', 'Hickerson.AnalyticDefs'], proof)
    else:
        run(verify, proof)
    # Reuse the exact path and compiler used by the upstream verifier.
    sys.path.insert(0, str(formal))
    import check34 as upstream
    env = dict(upstream.env)
    env['LEAN_PATH'] = str(lib) + os.pathsep + env['LEAN_PATH']
    (lib / 'upstream').mkdir(parents=True, exist_ok=True)
    if args.jacobi_only:
        for name in ['JacobiClass', 'NormEscape', 'SharedNorm', 'NormSupport']:
            run([upstream.lean, '-j', '1', '-o', lib / 'upstream' / (name + '.olean'),
                 'upstream/' + name + '.lean'], root, env)
        print('Checked the Jacobi and norm arguments without a spectral input.')
        return
    files = ['GainAdapter', 'DeepAdapter']
    if not args.adapters_only:
        files.append('PairBridge')
    if not args.pair_only:
        files.append('HickersonAdapter')
    if not args.pair_only or args.level_table:
        files.extend(['JuHeight', 'JuDistance', 'JuPrice', 'JuFinish'])
    if not args.adapters_only and not args.pair_only:
        files.append('HickersonBridge')
    for name in files:
        run([upstream.lean, '-j', '1', '-o', lib / 'upstream' / (name + '.olean'),
             'upstream/' + name + '.lean'], root, env)
    if args.level_table:
        audit = [*py, 'multi/audit_ju.py', args.level_table.resolve(), '--specialize']
        if not args.pair_only and not args.adapters_only:
            audit.append('--two-factor')
        run(audit, root, env)
    if args.adapters_only:
        print('Adapters only. Hickerson.Final was not linked.')
    elif args.pair_only:
        print('Analytic pair proof linked. Hickerson.Final was not imported.')
    else:
        print('Hickerson.Final linked. The sharp odd estimate remains separate.')


if __name__ == '__main__':
    main()
