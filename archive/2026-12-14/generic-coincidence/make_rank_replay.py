"""Translate only validated integer/Boolean rank rows to a Lean data module.
The independent exact geometry oracle must run before this generator. Lean's
checkInput independently checks target bounds, selected original ordinals,
loss flags and descending ranks; it is not a parser for arbitrary Lean source.
"""
import json
import sys
from pathlib import Path

def nat(x):
    if type(x) is not int or x < 0:
        raise ValueError('natural number expected')
    return str(x)

def generate(source, dst):
    cases = {}
    for line in Path(source).read_text().splitlines():
        if line.startswith('CASE|'):
            _,name,summary=line.split('|',2)
            if name not in ('2','3','4','5','10','nonunit') or name in cases:
                raise ValueError('unknown or repeated case')
            cases[name]=(json.loads(summary),[])
        elif line.startswith('ROW|'):
            _,name,body=line.split('|',2); row=json.loads(body)
            if row[0]!=len(cases[name][1]):raise ValueError('row ordering')
            targets=[nat(edge[0]) for edge in row[5]]
            loss='true' if row[6][0]>=0 else 'false'
            rank=nat(row[7]);ordinal='none' if row[8]==-1 else f'some {nat(row[8])}'
            cases[name][1].append('⟨#['+','.join(targets)+f'],{loss},{rank},{ordinal}⟩')
    if set(cases)!=set(('2','3','4','5','10','nonunit')):raise ValueError('incomplete fixtures')
    output=['import CoreRank','open Psc.GenericRank','set_option maxRecDepth 10000','set_option maxHeartbeats 0']
    for name,(summary,rows) in cases.items():
        if len(rows)!=summary[1]:raise ValueError('row count mismatch')
        chunks=[]
        for i in range(0,len(rows),32):
            ident=f'chunk_{name}_{i//32}'
            output.append(f'def {ident} : Array InputRow := #['+',\n'.join(rows[i:i+32])+']')
            chunks.append(ident)
        output.append(f'def case_{name} : Array InputRow := (#['+','.join(chunks)+'] : Array (Array InputRow)).foldl (fun acc xs => acc ++ xs) #[]')
    output.append('def main : IO Unit := do')
    for name in cases:
        output.append(f'  unless checkInput case_{name} do throw (IO.userError "rank refusal {name}")')
        output.append(f'  IO.println "LEAN RANK {name} {cases[name][0][1]}"')
    # Adversarial controls mutate the exact row data, not a proxy graph.
    output.extend(['  let r := case_2[0]!', '  let badTarget := case_2.set! 0 {r with targets := #[case_2.size]}',
        '  let badRank := case_2.set! 0 {r with rank := case_2.size}',
        '  let badOrdinal := case_2.set! 0 {r with ordinal := some r.targets.size}',
        '  for bad in [badTarget, badRank, badOrdinal] do',
        '    if checkInput bad then throw (IO.userError "forged rank row accepted")',
        '  IO.println "LEAN RANK REFUSALS 3"'])
    Path(dst).write_text('\n'.join(output)+'\n')

if __name__=='__main__':generate(*sys.argv[1:])
