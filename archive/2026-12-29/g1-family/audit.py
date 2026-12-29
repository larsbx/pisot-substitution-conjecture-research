"""Audit every named proof and require only Lean standard axioms."""
from pathlib import Path
import re,subprocess,sys
files="Family Proof Literal Bridge Words Signs Result Geometry Exact Controls Witness K1 K2 K3 K4".split()
names=[]
for name in files:
    s=Path(name+".lean").read_text()
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',re.sub(r'/-.*?-/|--[^\n]*','',s,flags=re.S)):
        sys.exit('unexpected declaration or proof shortcut in '+name)
    ns='Family' if name[0]!='K' else name
    names += [ns+'.'+d for d in re.findall(r'^theorem (\w+)',s,re.M)]
audit='import Exact\nimport Witness\n' + ''.join('#print axioms '+n+'\n' for n in names)
r=subprocess.run(['lean','--stdin'],input=audit,text=True,stdout=subprocess.PIPE)
print(r.stdout,end='')
r.check_returncode()
seen=[]
for line in r.stdout.splitlines():
    m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
    if not m: sys.exit('unexpected receipt '+line)
    if m[2] and set(m[2].split(', '))-{'propext','Classical.choice','Quot.sound'}: sys.exit(line)
    seen.append(m[1])
if seen!=names or len(set(names))!=len(names) or len(names)!=66: sys.exit(('receipt count or names',len(names)))
print('PASS',len(names),'named theorems, standard axioms only')
