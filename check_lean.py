"""Rebuild from the extracted Lean sources with a prebuilt Mathlib environment."""
from pathlib import Path
from collections import Counter
import re,subprocess,os,tempfile,shutil,sys

MOD='Defs Rows Word NoRounds Family Controls Audit Visits Columns Sec3 Sec3Proof Window Relaxed Theorems Controls2 Audit2 Relabel'.split()
ALLOWED={'propext','Classical.choice','Quot.sound'}
root=Path(__file__).resolve().parent
names=[]
def audit(log):
    actual=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",log,re.M)
    if set(names)!=set(n for n,a in actual) or len(names)!=163 or len(actual)!=163:
        raise ValueError("Axiom coverage mismatch")
    for n,a in actual:
        if a and not set(a.split(', '))<=ALLOWED:raise ValueError((n,a))
    print("PASS: 17 modules, 163 reports covering 163 lemma and theorem names")
    print(Counter(a or 'none' for _,a in actual))

def run():
    for m in MOD:
        s=(root/'Problem02'/(m+'.lean')).read_text(encoding='utf-8')
        if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b',s):
            raise ValueError('unexpected token in '+m)
        names.extend('Problem02.'+n for n in re.findall(r'^(?:lemma|theorem) (\S+)',s,re.M))
    if sys.argv[1:]==['--reports-only']:
        print('Checking recorded reports only. No Lean compilation in this mode.')
        audit((root/'records'/'axioms.txt').read_text(encoding='utf-8'))
        return
    lean=shutil.which('lean') or sys.exit('lean not on PATH')
    version=subprocess.check_output([lean,'--version'],text=True)
    print(version,flush=True)
    if '4.19.0' not in version:raise ValueError('Use Lean 4.19.0')
    paths=[str(Path(p).resolve()) for p in os.getenv('LEAN_PATH','').split(os.pathsep) if p]
    log=''
    with tempfile.TemporaryDirectory() as d:
        work=Path(d)
        shutil.copytree(root/'Problem02',work/'Problem02',ignore=shutil.ignore_patterns('*.olean','*.ilean'))
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(work)]+paths))
        env.setdefault('LEAN_NUM_THREADS','1')
        for m in MOD:
            print('Compiling',m,flush=True)
            stem='Problem02/'+m
            p=subprocess.run([lean,'-DwarningAsError=true','-DautoImplicit=false','-o',stem+'.olean',stem+'.lean'],
                cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8')
            if p.returncode:sys.exit(p.stdout or ('Lean exited '+str(p.returncode)+' on '+m))
            log+=p.stdout+'\n'
    audit(log)

if __name__=='__main__':run()
