"""Rebuild from the pinned #754 archive and both original Actions artifacts."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
archive = here.parent / 'g1-native-family'
sys.path.insert(0, str(archive))
import replay

source = 'aad7810296e9e535cdb97e72386c8ba4a90f3884'
def execute(root, inputs, tmp):
    out = tmp / 'machine'
    obs = tmp / 'observed'
    out.mkdir()
    obs.mkdir()
    for name in ['ordered.zip','receipts.zip']:
        shutil.copyfile(inputs / name, obs / name)
    for p in list(here.glob('*.lean')) + [here/f for f in ['combine.py','evidence.py','project.py','compare_producer.py','check_compare.py','discovery.py']]:
        shutil.copyfile(p, out/p.name)
    version = subprocess.check_output(['lean','--version'],text=True)
    if '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' not in version:
        sys.exit('expected Lean 4.36.0 release')
    print(version,flush=True)
    modules = replay.prepare(root, out)
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join([str(out)] + [str(Path(x).resolve()) for x in
        env.get('LEAN_PATH','').split(os.pathsep) if x])
    def py(name,*args):
        subprocess.run([sys.executable,name+'.py',*args],cwd=out,check=True)
    py('evidence',root/'oracles/python/renewal_certificate.py')
    py('project')
    py('check_compare',obs)
    py('combine')
    py('discovery',obs)
    if '--inputs-only' in sys.argv[2:]:
        return

    def lean(*args):
        print('lean',*args,flush=True)
        p = subprocess.run(['lean','-j2','-s','524288',*args],env=env,cwd=out,
                           text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(p.stdout,flush=True)
        p.check_returncode()
        if 'sorryAx' in p.stdout or 'declaration uses ' + chr(96) + 'sorry' in p.stdout:
            sys.exit('incomplete proof')
        return p.stdout
    lean('-o','DiscoveryBase.olean','DiscoveryBase.lean')
    lean('--run','Discovery.lean',str(obs))
    names = [m for m in modules if m.startswith('PscVerif.') or m in
             ['RenewalReflection','NativeEnumeration','PacketLengthBound','ProducerRefinement','FIFOCompleteness']]
    for name in names + ['ObservedBase','Machine','Preflight64','Binding','QueueSafety','FastCanonical']:
        path = name.replace('.','/')
        log = lean('-o',path+'.olean',path+'.lean')
        audit = re.findall(r'^#print axioms (\S+)',(out/(path+'.lean')).read_text(),re.M)
        for th in audit:
            if f"'{th}' does not depend on any axioms" in log:
                continue
            match = re.search(re.escape("'"+th+"' depends on axioms: ")+r'\[([^\]]*)\]',log)
            if not match or not set(match[1].split(', ')) <= replay.ALLOWED:
                sys.exit('missing or unexpected dependencies: '+th)
    lean('--run','ArithmeticReplay.lean',str(obs))
    lean('--run','WordsReplay.lean',str(obs))
    lean('--run','Refusals.lean',str(obs),source)
    if '--full' in sys.argv[2:]:
        lean('--run','Observed.lean',str(obs),source)
    else:
        regular = (out/'Observed.lean').read_text()
        tail = ',"01/22/100"] do'
        if regular.count(tail) != 1:
            raise ValueError('unexpected stream list')
        (out/'Small.lean').write_text(regular.replace(tail,'] do'))
        lean('--run','Small.lean',str(obs),source)

if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        execute(here.parents[2],Path(sys.argv[1]).resolve(),Path(tmp))
