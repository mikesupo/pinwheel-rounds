"""S.A.I.L. Problem 02, Lean build Stages 1 and 2 (Claude): rebuild and audit.

Rebuilds the sixteen modules of Problem02/ (seven of Stage 1, unchanged, and nine of
Stage 2) in a fresh temporary folder with plain `lean`, warnings as errors, checks the
axiom report of every theorem and lemma listed in Audit.lean and Audit2.lean, then runs
eleven deliberately wrong variants (five of Stage 1, six of Stage 2), each of which must
be rejected. A variant of one module may be checked through a later module that uses it.
Needs Lean 4.19.0 on PATH and a built Mathlib v4.19.0 (with its dependencies) on
LEAN_PATH, for example under `lake env` in a Mathlib v4.19.0 project. Usage:
    python3 -I lean_build.py PATH/TO/FOLDER_CONTAINING_Problem02
Never writes into that folder."""
import os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

MODULES = ['Defs', 'Rows', 'Word', 'NoRounds', 'Family', 'Controls', 'Audit',
           'Visits', 'Columns', 'Sec3', 'Sec3Proof', 'Window', 'Relaxed', 'Theorems',
           'Controls2', 'Audit2']
OK_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
MUTATIONS = [
    ('NoRounds', [('n < f t + (strictSet n f).card * b) :',
                   'n ≤ f t + (strictSet n f).card * b) :')],
     'no_round_pos with n <= f t + s*b for the other short tasks'),
    ('NoRounds', [('(hstrict : (strictSet n f).card + 2 ≤ k)',
                   '(hstrict : (strictSet n f).card + 1 ≤ k)')],
     'no_round_pos allowing k - 1 strict tasks'),
    ('NoRounds', [('(hz : n + b ≤ f z)\n    (hd', '(hz : n + b ≤ f z + 1)\n    (hd')],
     'no_round_pos with z advancing only b - 1 per row'),
    ('Family', [('def famD (m b e : ℕ) : ℕ := m + b + e + 1', 'def famD (m b e : ℕ) : ℕ := m + b + e'),
                ('famD m b e + m * b = famN m b e + 1', 'famD m b e + m * b = famN m b e')],
     'family with middle requirement d - 1'),
    ('Rows', [('k - 1 ≤ (shortSet n f).card := by\n  have h1 := cnt_ge_row',
               'k ≤ (shortSet n f).card := by\n  have h1 := cnt_ge_row')],
     'lower bound k instead of k - 1'),
    # Stage 2
    ('Sec3', [('else if v = 0 then Hc m b (m + 1) + (t - m - nMain m b) - 1\n',
               'else if v = 0 then Hc m b (m + 1) + (t - m - nMain m b)\n'),
              ('(if v = 0 then Hc m b (m + 1) + (t - m - nMain m b) - 1\n',
               '(if v = 0 then Hc m b (m + 1) + (t - m - nMain m b)\n')],
     'Section 3 with the F tail at N + u in row 0 (meets A at n)', 'Sec3Proof'),
    ('Relaxed', [('rxP m b e t v + famReq m b e (famD m b e - 1) ⟨t, ht⟩ ≤',
                  'rxP m b e t v + famReq m b e (famD m b e) ⟨t, ht⟩ ≤')],
     'relaxed word with A at requirement d instead of d - 1'),
    ('Relaxed', [('     else Hc m b (m + 1) + (t - m - nMain m b))',
                  '     else Hc m b (m + 1) + (t - m - nMain m b) - 1)'),
                 ('    rxcol m b e t v = Hc m b (m + 1) + (t - m - nMain m b) := by',
                  '    rxcol m b e t v = Hc m b (m + 1) + (t - m - nMain m b) - 1 := by')],
     'relaxed word with the F tail at N + u - 1 (meets T at N)'),
    ('Theorems', [('(k = 5 ∧ 15 ≤ n)', '(k = 5 ∧ 14 ≤ n)')],
     'range k = 5 with n >= 14'),
    ('Window', [('(hf : ∀ t, f t ≤ k * n)', '(hf : ∀ t, f t ≤ k * n + 1)')],
     'window form = gap form with requirements up to kn + 1'),
    ('Controls2', [('def man_sec3_6_18 : List ℕ := [', 'def man_sec3_6_18 : List ℕ := [1 + ')],
     'manuscript word at (6, 18) with its first entry changed'),
]


def main():
    src = Path(sys.argv[1]).resolve() / 'Problem02'
    lean = shutil.which('lean') or sys.exit('lean not on PATH')
    print(subprocess.check_output([lean, '--version'], text=True).strip())
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        (tmp / 'Problem02').mkdir()
        for m in MODULES:
            shutil.copy(src / (m + '.lean'), tmp / 'Problem02' / (m + '.lean'))
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(
            [str(tmp)] + [p for p in os.environ.get('LEAN_PATH', '').split(os.pathsep) if p]))

        def run(args):
            return subprocess.run([lean, '-DautoImplicit=false', '-DwarningAsError=true'] + args,
                                  cwd=tmp, env=env, text=True, encoding='utf-8',
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        reports = {}
        for m in MODULES:
            path = 'Problem02/' + m + '.lean'
            text = (tmp / path).read_text(encoding='utf-8')
            if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b', text):
                sys.exit('forbidden token in ' + m)
            p = run(['-o', 'Problem02/' + m + '.olean', path])
            if p.returncode:
                sys.exit(m + ' FAILED\n' + p.stdout)
            for name, axs in re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", p.stdout):
                reports[name] = set(re.split(r',\s*', axs))
            for name in re.findall(r"'([\w.]+)' does not depend on any axioms", p.stdout):
                reports[name] = set()
            print('built', m)
        bad = {n: a for n, a in reports.items() if not a <= OK_AXIOMS}
        if bad:
            sys.exit('non-standard axioms: ' + repr(bad))
        listed = []
        for a in ('Audit', 'Audit2'):
            audit = (tmp / 'Problem02' / (a + '.lean')).read_text(encoding='utf-8')
            listed += re.findall(r'#print axioms (\S+)', audit)
        if len(listed) != len(set(listed)):
            sys.exit('a declaration is listed twice')
        missing = [n for n in listed if n not in reports]
        if missing:
            sys.exit('no axiom report for ' + repr(missing))
        print(f'build PASS: {len(MODULES)} modules, {len(reports)} axiom reports '
              f'({len(listed)} listed in the audits), only propext, Classical.choice, Quot.sound')
        for key in ['Problem02.lower_bound', 'Problem02.counterexample_short',
                    'Problem02.no_round_pos', 'Problem02.family_no_round',
                    'Problem02.family_no_round_ge', 'Problem02.family_minimal',
                    'Problem02.counterexample_5_15', 'Problem02.threshold_5_15',
                    'Problem02.sec3_schedule', 'Problem02.relaxed_round', 'Problem02.corollary2',
                    'Problem02.window_iff', 'Problem02.params_exist', 'Problem02.theorem1',
                    'Problem02.theorem1_window', 'Problem02.counterexample_short_window',
                    'Problem02.corollary2_kn', 'Problem02.corollary2_window',
                    'Problem02.sec3Word_6_18', 'Problem02.rxWord_7_17']:
            print('  ', key, sorted(reports[key]))
        for mut in MUTATIONS:
            mod, edits, why = mut[:3]
            check = mut[3] if len(mut) > 3 else mod
            s = (tmp / 'Problem02' / (mod + '.lean')).read_text(encoding='utf-8')
            for old, new in edits:
                if s.count(old) != 1:
                    sys.exit('mutation target changed: ' + why)
                s = s.replace(old, new)
            if check == mod:
                (tmp / 'Mut.lean').write_text(s, encoding='utf-8')
                p = run(['Mut.lean'])
            else:
                # build the changed module alone, then check the later module against it
                # (a copy of the built modules, with the changed one rebuilt in place)
                alt = tmp / 'alt'
                shutil.rmtree(alt, ignore_errors=True)
                (alt / 'Problem02').mkdir(parents=True)
                for m2 in MODULES[:MODULES.index(mod)]:
                    shutil.copy(tmp / 'Problem02' / (m2 + '.olean'), alt / 'Problem02')
                (alt / 'Problem02' / (mod + '.lean')).write_text(s, encoding='utf-8')
                rest = [p for p in env['LEAN_PATH'].split(os.pathsep) if p and p != str(tmp)]
                env2 = dict(env, LEAN_PATH=os.pathsep.join([str(alt)] + rest))
                q = subprocess.run([lean, '-DautoImplicit=false', '-o',
                                    str(alt / 'Problem02' / (mod + '.olean')),
                                    str(alt / 'Problem02' / (mod + '.lean'))],
                                   cwd=alt, env=env2, text=True, encoding='utf-8',
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if q.returncode:
                    sys.exit('changed module did not build: ' + why + '\n' + q.stdout)
                shutil.copy(tmp / 'Problem02' / (check + '.lean'), alt / 'Mut.lean')
                p = subprocess.run([lean, '-DautoImplicit=false', '-DwarningAsError=true',
                                    'Mut.lean'], cwd=alt, env=env2, text=True,
                                   encoding='utf-8', stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT)
            if p.returncode == 0 or 'error' not in p.stdout:
                sys.exit('mutation ACCEPTED (should fail): ' + why)
            if 'object file' in p.stdout or 'unknown module' in p.stdout:
                sys.exit('mutation check could not load its modules: ' + why + '\n' + p.stdout)
            first = next(l for l in p.stdout.splitlines() if 'error' in l)
            print('mutation rejected (' + why + '):', first.split('Mut.lean:')[-1][:90])
    print('lean_build PASS')


if __name__ == '__main__':
    main()
