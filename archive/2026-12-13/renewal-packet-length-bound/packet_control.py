"""Independent exact cubic-field controls for the integer length bound.

Uses the pinned field sign/scale oracle and the separate literal BPA oracle.
This is bounded independent evidence, not serialized Lean packet reflection.
"""
import copy
import hashlib
import json
import pathlib
import runpy
import sys
from collections import deque
from fractions import Fraction as Q
from functools import lru_cache
import sympy as sp

FIELD_HASH = '3a6095b4f9fb7cd8f7923bc4391bffe5035b8018e849506464ca1a844320559c'
RENEWAL_HASH = 'c58e46172a59efa9abffe7b3384b403f4c8669b70d9c639e56c89254bcbc611e'
RENEWAL_REV = 'dfc13b113f60560320f0aa0245b216c072be72e2'
Z = (0, 0, 0)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def count(word):
    return tuple(word.count(a) for a in range(3))


def plus(x, y):
    return tuple(a+b for a,b in zip(x,y))


def minus(x, y):
    return tuple(a-b for a,b in zip(x,y))


def mul_scalar(n, x):
    return tuple(n*a for a in x)


def diagonal(p):
    return p[0] == p[1] and p[2] == Z


def algebra(sigma, field):
    M = sp.Matrix([[w.count(a) for w in sigma] for a in range(3)])
    x = sp.Symbol('x')
    chi = tuple(int(c) for c in reversed(M.charpoly(x).all_coeffs()[1:]))
    lo, hi = field['isolate_perron'](chi, Q(1, 2**40))
    lower = field['lower']
    @lru_cache(None)
    def sign(z):
        if z == Z:
            return 0
        if lower(z, lo, hi) > 0:
            return 1
        if lower(mul_scalar(-1,z), lo,hi) > 0:
            return -1
        return field['comparison'](chi,z)[0]
    # A polynomial cross product of two actual columns of M-xI is a left
    # nullvector at the root. Independently check every scaling equation.
    A = M-x*sp.eye(3)
    def coeff(z):
        p=sp.Poly(z,x)
        require(p.degree() <= 2, 'Perron coefficients exceed degree two')
        return tuple(int(p.nth(i)) for i in range(3))
    lengths = None
    for i,j in [(0,1),(0,2),(1,2)]:
        c = tuple(coeff(v) for v in A[:,i].cross(A[:,j]))
        if all(sign(z)<0 for z in c):
            c=tuple(mul_scalar(-1,z) for z in c)
        if all(sign(z)>0 for z in c) and all(
            tuple(sum(M[a,b]*c[a][i] for a in range(3)) for i in range(3))
            == field['mul_beta'](chi,c[b]) for b in range(3)):
            lengths=c
            break
    require(lengths is not None,'no positive exact Perron vector')
    K=next((k for k in range(1,17) if all(v>0 for v in M**k)),None)
    require(K is not None,'primitive power cap exhausted')
    return M,chi,lengths,K,sign


def construct(sigma, field, cap=10000):
    M,chi,lengths,K,sign=algebra(sigma,field)
    m=max(1,max(map(len,sigma)))
    def interior(p):
        a,b,d=p
        z=tuple(sum(d[j]*lengths[j][i] for j in range(3)) for i in range(3))
        return sign(plus(z,lengths[a]))>0 and sign(minus(lengths[b],z))>0
    def children(p):
        a,b,d=p
        md=tuple(int(sum(M[i,j]*d[j] for j in range(3))) for i in range(3))
        for i,u in enumerate(sigma[a]):
            for j,v in enumerate(sigma[b]):
                q=(u,v,plus(md,minus(count(sigma[a][:i]),count(sigma[b][:j]))))
                if interior(q):
                    yield q,i,j
    seeds=set()
    for a in range(3):
        for b in range(3):
            if a==b: continue
            u,v=(a,b),(b,a)
            for i in range(2):
                for j in range(2):
                    p=(u[i],v[j],minus(count(u[:i]),count(v[:j])))
                    if interior(p): seeds.add(p)
    states=sorted(seeds)
    ids={p:i for i,p in enumerate(states)}
    rows=[]
    i=0
    while i<len(states):
        row=[]
        for q,a,b in children(states[i]):
            if q not in ids:
                require(len(states)<cap,'packet cap exhausted')
                ids[q]=len(states)
                states.append(q)
            row.append([ids[q],a,b])
        rows.append(row)
        i+=1
    reverse=[[] for _ in states]
    ranks=[None]*len(states)
    todo=deque()
    for i,p in enumerate(states):
        if diagonal(p):
            ranks[i]=0
            todo.append(i)
    for i,row in enumerate(rows):
        for j,_,_ in row: reverse[j].append(i)
    while todo:
        q=todo.popleft()
        for i in reverse[q]:
            if ranks[i] is None:
                ranks[i]=ranks[q]+1
                todo.append(i)
    require(all(x is not None for x in ranks),'unproductive full packet carrier')
    D=max(ranks,default=0)
    return {'sigma':[list(w) for w in sigma], 'chi':list(chi),
            'lengths':[list(z) for z in lengths], 'K':K,'m':m,'D':D,
            'L':2*m**(D+K),'seed_ids':sorted(ids[p] for p in seeds),
            'states':[[a,b,list(d)] for a,b,d in states], 'rows':rows,'ranks':ranks}


def verify(payload, field):
    sigma=tuple(tuple(w) for w in payload['sigma'])
    expected=construct(sigma,field)
    require(payload==expected,'forged or incomplete literal ranked packet certificate')


def main():
    field_path, oracle_path, output = map(pathlib.Path,sys.argv[1:])
    require(hashlib.sha256(field_path.read_bytes()).hexdigest()==FIELD_HASH,'field source drift')
    require(hashlib.sha256(oracle_path.read_bytes()).hexdigest()==RENEWAL_HASH,'renewal source drift')
    field=runpy.run_path(str(field_path))
    renewal=runpy.run_path(str(oracle_path))
    output.mkdir(parents=True,exist_ok=True)
    for name,literal in [('nonunit','1/0112/001'),('trib','01/02/0')]:
        sigma=tuple(tuple(w) for w in renewal['literal_sigma'](literal))
        p=construct(sigma,field)
        verify(p,field)
        caps=(20000,100000,20000000)
        data=list(renewal['OrderedClosure'](sigma,*caps).records(sigma,RENEWAL_REV,*caps))
        summary=data[-1]
        require(summary['max_first_return_length']<=p['L'],'length bound violated')
        require(summary['nonproductive_count']==0,'unexpected nonproductivity')
        (output/(name+'.json')).write_text(json.dumps(p,sort_keys=True,separators=(',',':'))+'\n')
        print(f"EXACT {name} packets={len(p['states'])} D={p['D']} K={p['K']} m={p['m']} L={p['L']} observed={summary['max_first_return_length']}")
        if name=='nonunit':
            cases={}
            q=copy.deepcopy(p);q['rows'][0].pop();cases['omitted-edge']=q
            q=copy.deepcopy(p);q['ranks'][next(i for i,r in enumerate(q['ranks']) if r>0)]=0;cases['false-rank']=q
            q=copy.deepcopy(p);q['K']=0;cases['false-primitive-power']=q
            q=copy.deepcopy(p);q['seed_ids'].pop();cases['missing-seed']=q
            q=copy.deepcopy(p);q['L']-=1;cases['forged-length-bound']=q
            q=copy.deepcopy(p);q['states'].append([0,0,[1,0,0]]);q['rows'].append([]);q['ranks'].append(0);cases['boundary-only']=q
            for case,q in cases.items():
                if case in ('false-primitive-power','forged-length-bound'):
                    (output/(case+'.json')).write_text(json.dumps(q,sort_keys=True,separators=(',',':'))+'\n')
                try: verify(q,field)
                except ValueError: print('REFUSE',case)
                else: raise AssertionError(case)
    return 0


if __name__=='__main__': sys.exit(main())
