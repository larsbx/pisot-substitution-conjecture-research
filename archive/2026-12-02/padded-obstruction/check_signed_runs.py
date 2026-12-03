"""Independent finite regression, not a canonical kernel or a proof.
Deterministic: all reduced words on ±1,±2,±3 through length five.
Literal matrices use a full finite geometric inverse, independently of runs.
"""
from itertools import product
from math import prod


def need(p, label):
    if not p:
        raise AssertionError(label)


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def add(a, b, c=1):
    return [[x+c*y for x,y in zip(ar,br)] for ar,br in zip(a,b)]


def mul(a,b):
    n=len(a)
    return [[sum(a[i][k]*b[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def shift(labels,a):
    n=len(labels)+1
    return [[int(j==i+1 and i<len(labels) and labels[i]==a) for j in range(n)] for i in range(n)]


def geometric_inverse(x):
    n=len(x); out=eye(n); p=eye(n)
    for k in range(1,n):
        p=mul(p,x); out=add(out,p,(-1)**k)
    need(mul(p,x)==[[0]*n for _ in range(n)], 'nilpotence cap')
    return out


def compress(w):
    rs=[]
    for a in w:
        if rs and rs[-1][0]==abs(a):
            k,e=rs[-1]; rs[-1]=(k,e+(1 if a>0 else -1))
        else:
            rs.append((abs(a),1 if a>0 else -1))
    return rs


def expand(rs):
    return tuple(a if e>0 else -a for a,e in rs for _ in range(abs(e)))


def reduced(n):
    alphabet=(-3,-2,-1,1,2,3)
    for w in product(alphabet,repeat=n):
        if all(a!=-b for a,b in zip(w,w[1:])):
            yield w


def evaluate(w, labels):
    n=len(labels)+1; out=eye(n)
    for a in w:
        x=shift(labels,abs(a))
        out=mul(out,add(eye(n),x) if a>0 else geometric_inverse(x))
    return out


def main():
    cases=runs=negative=0
    by_length=[]
    for length in range(1,6):
        count=0
        for w in reduced(length):
            rs=compress(w); labels=[a for a,_ in rs]; n=len(rs)+1
            need(expand(rs)==w, 'literal reconstruction')
            need(all(e!=0 for _,e in rs), 'nonzero exponent')
            need(all(a!=b for a,b in zip(labels,labels[1:])), 'maximality')
            literal=evaluate(w,labels); factored=eye(n)
            for a,e in rs:
                x=shift(labels,a)
                need(mul(x,x)==[[0]*n for _ in range(n)], 'shift square zero')
                f=add(eye(n),x,e)
                need(f==evaluate(expand([(a,e)]),labels), 'signed run binding')
                factored=mul(factored,f)
                runs+=1; negative+=int(e<0)
            need(literal==factored, 'whole word binding')
            need(literal[0][-1]==prod(e for _,e in rs)!=0, 'nonzero corner')
            need(literal!=eye(n), 'separation')
            count+=1; cases+=1
        by_length.append(count)
    # Controls for missing adjacent-distinctness, exponent nonzero, positivity
    # of run count, sign and truncation. They are deliberately outside the theorem.
    x=shift([1,1],1)
    need(mul(x,x)[0][2]==1, 'adjacent repeat breaks square-zero')
    need(evaluate((1,1),[1,1])!=add(eye(3),x,2), 'wrong linearization')
    need(evaluate((),[])==eye(1), 'empty word')
    need(add(eye(2),shift([1],1),0)==eye(2), 'zero exponent')
    need(evaluate((-1,),[1])[0][1]==-1, 'sign control')
    need(evaluate((1,2,-1,-2),[1])==eye(2), 'insufficient target degree')
    print('words_by_length', *by_length)
    print('reduced_words',cases)
    print('signed_run_binding_checks',runs)
    print('negative_run_checks',negative)
    print('whole_word_bindings',cases)
    print('nonzero_corner_checks',cases)
    print('negative_control_groups',5)

if __name__=='__main__':
    main()
