"""Independent finite FIFO controls, using the existing literal row oracle."""
from collections import deque
import runpy
import sys

oracle=runpy.run_path(sys.argv[1])
cases=[("01/02/0",6,4,44,15,4),("1/0112/001",69,53,5764,492,26),
       ("0/1/2",3,2,12,6,1),("01/22/100",1502,48020,16424208,30384,306)]
def dequeue(sigma,S,L,fuel):
    pending=deque(oracle["seeds"]())
    seen=set()
    ordered=[]
    pops=0
    max_row=0
    while pending:
        if pops==fuel: return "fuel",ordered,pops,max_row
        p=pending.popleft()
        pops+=1
        if p in seen: continue
        if len(seen)>=S: return "states",ordered,pops,max_row
        if len(p[0])>L: return "length",ordered,pops,max_row
        seen.add(p);ordered.append(p)
        row=oracle["literal_row"](sigma,p)[0]
        max_row=max(max_row,len(row))
        pending.extend(oracle["normalize"](q) for q in row)
    return "complete",ordered,pops,max_row

for literal,n,L,E,pops,B in cases:
    sigma=oracle["literal_sigma"](literal)
    expected=oracle["OrderedClosure"](sigma,n,L,E)
    normals=[p for p,sign in zip(expected.states,expected.sign) if sign==1]
    status,ordered,actual,max_row=dequeue(sigma,n,L,pops)
    assert status=="complete" and ordered==normals and len(ordered)==n
    assert actual==pops and max_row==B and pops<=3+n*B
    assert dequeue(sigma,n,L,pops-1)[0]=="fuel"
    assert dequeue(sigma,n-1,L,pops)[0]=="states"
    # This full-row mathematical model refuses an overlength state. It
    # deliberately does not assert the streaming builder's precise early
    # refusal timing or resource consumption for that branch.
    assert dequeue(sigma,n,L-1,pops)[0]=="length"
    print("FIFO_EXACT",literal,n,pops,max_row,"duplicate_slots",pops-n)
print("FIFO_BOUNDARY_REFUSALS",len(cases)*3)
