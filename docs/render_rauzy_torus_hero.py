"""Presentation-only GIF renderer of the recorded Tribonacci return map.

Run from anywhere with Python 3.10+, Pillow, and DejaVu Sans/Mono installed.
No theorem-support calculations or covering verdicts are performed.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "evidence/rauzy-torus-2026-10-21/named.jsonl"
PIN = "ccc25feafbe34333aed11c9e0fbaf83ff95cbe51cf489606d5b845a1b21edc89"
W, H, AA = 960, 420, 2
TAU = 2 * math.pi
BG = (11, 20, 34)
PANEL = (16, 29, 46)
BORDER = (33, 52, 76)
TEXT = (222, 235, 249)
MUTED = (145, 171, 193)
CURVE = (65, 185, 235)
BACK = (40, 101, 139)
COLORS = ((59, 211, 188), (243, 162, 79), (168, 140, 250))
HEAD = (255, 218, 104)
R, r = 1.67, 0.67
YAW, TILT = math.radians(42), 0.44

def load_record():
    data = SOURCE.read_bytes()
    if hashlib.sha256(data).hexdigest() != PIN:
        raise ValueError("named evidence pin changed")
    rows = [json.loads(line) for line in data.splitlines()]
    row = next(x for x in rows if x["name"] == "tribonacci")
    if row["status"] != "diagnostic" or row["scale_bits"] != 40 or row["points"] != 8192:
        raise ValueError("unexpected named record")
    return row

def px(p):
    return tuple(round(x * AA) for x in p)

def font(size, kind="regular"):
    names = {"regular":"DejaVuSans.ttf", "bold":"DejaVuSans-Bold.ttf", "mono":"DejaVuSansMono.ttf"}
    return ImageFont.truetype(names[kind], size * AA)

def txt(d, at, label, color=TEXT, size=12, kind="regular"):
    d.text(px(at), label, fill=color, font=font(size, kind))

def line(d, points, color, width=1):
    d.line([px(p[:2]) for p in points], fill=color, width=max(1, round(width*AA)), joint="curve")

def dot(d, point, radius, color, outline=None):
    x,y=point[:2]
    d.ellipse(px((x-radius,y-radius,x+radius,y+radius)), fill=color, outline=outline, width=AA)

def mix(a,b,t):
    return tuple(round(x*(1-t)+y*t) for x,y in zip(a,b))

def torus(u,v,offset=0):
    a,b=TAU*u,TAU*v
    q=r+offset
    return ((R+q*math.cos(b))*math.cos(a),q*math.sin(b),(R+q*math.cos(b))*math.sin(a))

def normal(u,v):
    a,b=TAU*u,TAU*v
    return math.cos(b)*math.cos(a),math.sin(b),math.cos(b)*math.sin(a)

def project(p):
    x,y,z=p
    cp,sp,cy,sy=math.cos(TILT),math.sin(TILT),math.cos(YAW),math.sin(YAW)
    return (316+91*(x*sy-z*cy),232-91*(-x*sp*cy+y*cp-z*sp*sy),x*cp*cy+y*sp+z*cp*sy)

def visible(u,v):
    x,y,z=normal(u,v)
    return x*math.cos(TILT)*math.cos(YAW)+y*math.sin(TILT)+z*math.cos(TILT)*math.sin(YAW)>=0

def square(p):
    return 687+222*p[0],355-222*p[1]

def mod(x):
    return x-math.floor(x)

def wrap_segments(direction,end):
    events=[0.,end]
    for v in direction:
        if v==0: continue
        for k in range(math.floor(min(0,v*end))+1,math.ceil(max(0,v*end))):
            t=k/v
            if 1e-9<t<end-1e-9: events.append(t)
    events.sort()
    for a,b in zip(events,events[1:]):
        if b-a<1e-9: continue
        m=[math.floor(v*(a+b)/2) for v in direction]
        yield [[min(1,max(0,v*t-c)) for v,c in zip(direction,m)] for t in (a,b)]

def background():
    im=Image.new("RGB",(W*AA,H*AA),BG)
    d=ImageDraw.Draw(im)
    # Header and paired, quiet plotting surfaces.
    txt(d,(24,13),"PSC  /  GEOMETRIC REALIZATION",CURVE,11,"mono")
    txt(d,(24,30),"Tribonacci on the Rauzy torus",TEXT,25,"bold")
    txt(d,(708,18),"σ = (01, 02, 0)",MUTED,12,"mono")
    txt(d,(708,37),"DIAGNOSTIC • T²",MUTED,12,"mono")
    d.rounded_rectangle(px((18,75,634,381)),radius=13*AA,fill=PANEL,outline=BORDER,width=AA)
    d.rounded_rectangle(px((647,75,942,381)),radius=13*AA,fill=PANEL,outline=BORDER,width=AA)
    txt(d,(34,86),"EMBEDDED TORUS",MUTED,11,"mono")
    txt(d,(663,86),"FUNDAMENTAL DOMAIN",MUTED,11,"mono")
    txt(d,(687,108),"qₙ = −n(f₀, f₁) mod ℤ²",TEXT,12,"mono")
    # A translucent, lit torus rendered from the exact parameterization.
    quads=[]
    for i in range(96):
        for j in range(44):
            u,v=(i+.5)/96,(j+.5)/44
            points=[project(torus(a,b)) for a,b in ((i/96,j/44),((i+1)/96,j/44),((i+1)/96,(j+1)/44),(i/96,(j+1)/44))]
            nx,ny,nz=normal(u,v)
            lum=.22+.54*max(0,nx*.22+ny*.88+nz*.42)+.13*max(0,-nz)
            shade=mix(PANEL,(94,151,192),lum)
            quads.append((sum(p[2] for p in points)/4,points,shade))
    for _,points,col in sorted(quads,key=lambda a:a[0]):
        d.polygon([px(p[:2]) for p in points],fill=col)
    # Periodic parameter grid. Far lines are deliberately faint.
    for dim,count in ((0,18),(1,10)):
        for i in range(count):
            points=[(i/count,j/128) if dim==0 else (j/128,i/count) for j in range(129)]
            for a,b in zip(points,points[1:]):
                m=((a[0]+b[0])/2,(a[1]+b[1])/2)
                line(d,[project(torus(*a)),project(torus(*b))],(70,112,144) if visible(*m) else (39,68,94),.6)
    # The paired square has equal edge colors for the two quotient identifications.
    for a in (.25,.5,.75):
        line(d,[square((a,0)),square((a,1))],BORDER)
        line(d,[square((0,a)),square((1,a))],BORDER)
    for x in (0,1):
        line(d,[square((x,0)),square((x,1))],(69,144,175),1.1)
    for y in (0,1):
        line(d,[square((0,y)),square((1,y))],(125,111,173),1.1)
    txt(d,(675,357),"0",MUTED,11,"mono");txt(d,(901,357),"1",MUTED,11,"mono")
    txt(d,(674,125),"1",MUTED,11,"mono")
    # Legend. Orange/yellow never denotes a covering-degree verdict.
    line(d,[(24,399),(46,399)],CURVE,2.5);txt(d,(53,391),"Display interpolation",MUTED,12)
    for i,c in enumerate(COLORS):
        dot(d,(254+44*i,399),4,c)
        txt(d,(265+44*i,391),str(i),TEXT,12,"mono")
    txt(d,(386,391),"Next-letter return points",MUTED,12)
    dot(d,(626,399),4,HEAD);txt(d,(636,391),"Current position",MUTED,12)
    txt(d,(800,391),"Opposite edges identified",MUTED,10)
    return im

def frame(base,record,t):
    f0,f1=(x/(2**40) for x in record["freq_floor"][:2])
    direction=(-f0,-f1)
    im=base.copy();d=ImageDraw.Draw(im)
    # Sample the displayed continuous interpolation, not a claim about the
    # ternary translation flow (which lives on T³).
    ts=[i/90 for i in range(math.floor(t*90)+1)]
    if ts[-1]<t: ts.append(t)
    N=len(ts)-1
    path=[(direction[0]*a,direction[1]*a) for a in ts]
    projected=[project(torus(*p,.021)) for p in path]
    for front in (False,True):
        for i in range(N):
            a,b=path[i],path[i+1];m=((a[0]+b[0])/2,(a[1]+b[1])/2)
            if visible(*m)!=front: continue
            line(d,projected[i:i+2],CURVE if front else BACK,2.15 if front else 1.35)
    for a,b in wrap_segments(direction,t):
        line(d,[square(a),square(b)],CURVE,1.45)
    for n in range(math.floor(t)+1):
        p=(mod(n*direction[0]),mod(n*direction[1]));c=COLORS[record["letter"][n]]
        dot(d,project(torus(*p,.028)),3.1,c if visible(*p) else mix(PANEL,c,.62))
        dot(d,square(p),2.8,c)
    q=(mod(t*direction[0]),mod(t*direction[1]));p=project(torus(*q,.04))
    dot(d,p,8,mix(PANEL,HEAD,.22));dot(d,p,4.6,HEAD, (97,72,25))
    dot(d,square(q),4.6,HEAD,(97,72,25))
    txt(d,(34,352),f"Return time  {t:05.1f}",TEXT,12,"mono")
    txt(d,(34,366),f"f₀={f0:.8f}  f₁={f1:.8f}",MUTED,10,"mono")
    return im.resize((W,H),Image.Resampling.LANCZOS)

def render(output):
    record=load_record()
    base=background()
    # A bounded forward sweep; the GIF visibly restarts instead of implying
    # a closed irrational orbit. Fixed camera makes the motion legible.
    times=[4+36*i/59 for i in range(60)]
    frames=[frame(base,record,t) for t in times]
    # Reserve categorical and marker colors even though their regions are tiny.
    # A stable palette and a stable temporal sampling grid avoid shimmer.
    p=frames[-1].quantize(colors=112,method=Image.Quantize.MEDIANCUT)
    anchors=[BG,PANEL,BORDER,TEXT,MUTED,CURVE,BACK,*COLORS,HEAD,(97,72,25)]
    palette=Image.new("P",(1,1))
    rgb=(p.getpalette() or [])[:112*3]+[v for c in anchors for v in c]
    rgb += [0]*(768-len(rgb))
    palette.putpalette(rgb)
    frames=[im.quantize(palette=palette,dither=Image.Dither.NONE) for im in frames]
    delays=[85]*len(frames);delays[0]=400;delays[-1]=1100
    frames[0].save(output,save_all=True,append_images=frames[1:],duration=delays,loop=0,optimize=True,disposal=1)
    return len(frames)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,default=ROOT/"docs/rauzy-torus-hero.gif")
    args=parser.parse_args()
    print(f"Rendered {render(args.output)} frames to {args.output}")
