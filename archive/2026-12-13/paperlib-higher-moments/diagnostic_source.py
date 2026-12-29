"""Generate the scoped Lean diagnostic from exact native declaration bytes.
The native and cross-source workflow gates are still authoritative.
"""
import argparse,re,subprocess,pathlib
parser=argparse.ArgumentParser()
parser.add_argument("--psc",required=True)
parser.add_argument("--output",required=True,type=pathlib.Path)
args=parser.parse_args()
p=args.psc; b='da0b8fabd0f3655d2ddf92acd2fca9fb1052ef9d'
def show(name):return subprocess.check_output(['git','-C',p,'show',b+':proof/PscVerif/PscVerif/'+name+'.lean'],text=True)
def declaration(s,name):
 # exact bodies incl attributes; stop at doc comment, next theorem, section or def.
 pat=r'(?m)^(?:@\[simp\] )?(?:def|theorem) '+name+r'\b'
 i=re.search(pat,s).start()
 pat2=r'(?m)^(?:/\*|/-|--|(?:@\[simp\] )?(?:theorem|def|instance|end|section|variable|namespace)\b)'
 m=re.search(pat2,s[i+1:]);end=i+1+m.start() if m else len(s)
 return s[i:end].strip()+'\n'
out=['import Mathlib.Data.Real.Basic\nimport Mathlib.Data.Fintype.Fin\nimport Mathlib.Data.List.Basic\nimport Mathlib.Tactic.Ring\nimport Mathlib.Tactic.Push\nimport Mathlib.Tactic.FinCases\nimport Mathlib.Tactic.NormNum\n']
for mod, ns, names, opens in [('Binomial','Psc.Binomial',['n2','n2_append'],''),('Incidence','Psc.Incidence',['n3','n3_nil','n3_cons','n3_append'],'Psc.Binomial'),('Intertwiner3','Psc.Intertwiner3',['K3'],'Psc.Binomial Psc.Incidence'),('Defect4','Psc.Defect4',['n4','n4_nil','n4_cons','n4_append','K4'],'Psc.Binomial Psc.Incidence'),('Defect5','Psc.Defect5',['n5','n5_nil','n5_cons','n5_append','K5'],'Psc.Binomial Psc.Incidence Psc.Defect4')]:
 out.append('namespace '+ns+'\n'+('open '+opens+'\n' if opens else '')+'variable {α : Type*} [DecidableEq α]\n')
 for name in names: out.append(declaration(show(mod),name))
 out.append('end '+ns+'\n')
s=pathlib.Path(__file__).with_name('HigherPrefixCounts.lean').read_text()
s=s[s.index('namespace Psc.HigherPrefixCounts'):]
# Substitution projections are comprised solely of existing canonical k*_subst;
# this lightweight diagnostic excludes them rather than substitute assumptions.
for r in (3,4,5):
 start=s.index('theorem project'+str(r)+'_subst')
 stop=s.index('\n\ndef ',start) if r<5 else s.index('\n/-- Projection may lose',start)
 s=s[:start]+s[stop:]
 s=s.replace('#print axioms Psc.HigherPrefixCounts.project'+str(r)+'_subst\n','')
out.append(s)
args.output.write_text('\n'.join(out))
