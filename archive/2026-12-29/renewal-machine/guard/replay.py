"""Offline binding and kernel replay of the two retained #46 builds. No ELF execution."""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import os
import re
import subprocess
import argparse
from generate import defs
from totals import collect

HERE = Path(__file__).resolve().parent

PINS = [
    ('standalone.zip', '57de023cdb88e739fb9bb1627e676effe89d11c97e15fbaa5e6b25968a7a6a36',
     '9170ad77739d880e2e03f4155ee5a13c08dd4dce', 'ccfa935448ad2fa0418a5d546b1efa210d20bc84',
     '6ac69a2f06ac5f0ba59f505998f035f4561cfb6de8113191231d49efdcc5ad20', 0x21020, 0),
    ('standalone2.zip', '8c694cd6f77d38d682b23598c2a5f6d4878e5e730d63fc8d2e2cf17e14f46718',
     '805d809e2719dd17a80605b4017c0964e3c40db0', '4d90bd9334ec8e959c594c2b67d0b2c7e3f8bf5b',
     'd1a40304920eabe1612597481f8f4f3fd677a7cb888779ae4641288c63aa7700', 0x21120, 80),
]
RAW = {
    '01_02_0': 'eb98cae78ea384b0423cb0736272c01bb315808e6ac4f2c0df43fb46d62289d7',
    '0_1_2': '4b6437650738d2224d002bcd06be59e9a8f6aa689044096fb06bdc1d19f61c73',
    '1_0112_001': '25e2bf09e1326a05bb066853ece98dff94aeacb03ff9f437398747e56bef7f29',
    '01_22_100': '45d981cf9786e712b7453576c564b8ff1bcdf4078c51b7fefad1fe74cb68be1e',
}
OLD = b'aad7810296e9e535cdb97e72386c8ba4a90f3884'

def require(ok, what):
    if not ok:
        raise ValueError(what)

def check_streams(z, rev):
    for name, pin in RAW.items():
        with z.open(name+'.jsonl') as f:
            header = f.readline()
            marker = b'"source_revision":"'+rev.encode()+b'"'
            require(header.count(marker) == 1 and header.count(rev.encode()) == 1, name)
            h = sha256(header.replace(rev.encode(), OLD))
            for part in iter(lambda: f.read(1<<20), b''):
                h.update(part)
            require(h.hexdigest() == pin, 'stream mismatch: '+name)
    default = z.read('1_0112_001.jsonl')
    for old,new in [(20000,69),(100000,53),(20000000,5764)]:
        default = default.replace(f'cap":{old},'.encode(),f'cap":{new},'.encode(),1)
    require(default == z.read('exact.jsonl'), 'exact-budget stream')
    for key in ['68-53-5764','69-52-5764','69-53-5763','69-53-211','100000000-53-5764']:
        require(not z.read(key+'.stdout') and z.read(key+'.stderr') and
                f'REFUSE {key} exit=1 '.encode() in z.read('refusals.log'), key)
    print('PASS 4 archived streams, exact caps and 5 refusals')

def check_elf(path, data, off, shift):
    path.write_bytes(data)
    require(data[:6] == b'\x7fELF\x02\x01' and data[18:20] == b'\x3e\x00', '64-bit LE x86 ELF')
    text = subprocess.check_output(['readelf','-WS',path],text=True)
    line = next(x.split('.text ',1)[1].split() for x in text.splitlines() if ' .text ' in x)
    addr, start, size = (int(x,16) for x in line[1:4])
    require(addr == start and addr <= 0xe1c6 and off+186 <= addr+size, 'text mapping')
    names = subprocess.check_output(['nm','-nS',path],text=True).splitlines()
    syms = [s.split() for s in names if ' finite_exact::checked_int::checked_mul(' in s]
    require(len(syms)==1 and int(syms[0][0],16)==off and int(syms[0][1],16)==186, 'mul symbol')
    prod = next(s.split() for s in names if ' psc::renewal_certificate::produce(' in s)
    require(int(prod[0],16) == 0xe040+shift and int(prod[1],16)>0x920,'producer symbol')
    def target(end, count=4):
        return end + int.from_bytes(data[end-count:end], 'little', signed=True)
    for ret in [0xe1e6+shift,0xe861+shift]:
        require(data[ret-5]==0xe8 and target(ret)==off, 'call target')
    require(data[0xe1c6+shift:0xe1ce+shift]==bytes.fromhex('488dbc2400050000'),'first result address')
    require(data[0xe84c+shift:0xe85c+shift]==bytes.fromhex('be02000000488dbc24c80400004c89d2'),'second args')
    require(data[0xe70e+shift:0xe718+shift]==bytes.fromhex('49bfffffffffffffff7f'),'r15 constant')
    delta = 0xa0 if shift else 0
    require(target(0xe7d8+shift)==0xe736+shift and target(0xe74d+shift)==0xe991+shift,"inner branches")
    for end,count,dest in [(0xe23b,4,0xe0ec+shift),(0xe240,1,0xe2b6+shift),
                           (0xe8bf,4,0x136b3+delta),(0xe8f4,1,0xe92a+shift),
                           (0xe933,4,0x13710+delta),(0xe94f,4,0xe64e+shift)]:
        require(target(end+shift,count)==dest, 'branch destination '+hex(end+shift))
    require(target(off+104)==(0x3730 if shift else 0x3700),'error helper target')
    print(f'PASS ELF, checked_mul at {off:#x}, 186 bytes, both calls and branch targets')

def artifacts(work, root):
    images=[]
    for name,zh,rev,tree,bh,off,shift in PINS:
        require(sha256((root/name).read_bytes()).hexdigest()==zh, 'archive '+name)
        with ZipFile(root/name) as z:
            require(z.read('revision.txt').decode().splitlines()==[rev,tree], 'revision')
            b=z.read('producer')
            require(sha256(b).hexdigest()==bh==z.read('binary.sha256').decode().split()[0], 'binary')
            print(rev,bh)
            check_elf(work/'image', b, off, shift)
            check_streams(z,rev)
            images.append((b,off,shift))
    literal=(HERE/'Images.lean').read_text()
    require(defs(images)==literal, 'literal bytes mismatch')
    require(defs(images[::-1])!=literal, 'swapped builds')
    for i,(b,off,shift) in enumerate(images):
        for at in [off+95,off+96,0xe7a7+shift+10,0xe23e+shift,0xe8bf+shift+18]:
            changed=bytearray(b)
            changed[at]^=1
            copy=list(images)
            copy[i]=(changed,off,shift)
            require(defs(copy)!=literal, 'insensitive extraction')
    print('PASS two literal images, swapped inputs and 10 modified offsets')
    require(sha256((root/'canonical.zip').read_bytes()).hexdigest() ==
            '33f3b6bfebb71c95e4157132e2e3dd84c755ff7962a91f8d9d8a89dbeea41499','canonical archive')
    with ZipFile(root/'canonical.zip') as z:
        log=z.read('canonical.log').decode()
    with ZipFile(root/'standalone2.zip') as z:
        for name in RAW:
            digest=sha256()
            with z.open(name+'.jsonl') as f:
                for chunk in iter(lambda:f.read(1048576), b''):
                    digest.update(chunk)
            require(f'SOURCE {PINS[1][2]} {name}.jsonl {digest.hexdigest()}' in log,name)
            require(log.count('ACCEPT raw+First+indexed+fastEnforce '+name.replace('_','/')+' ')==1,name)
    print('PASS hosted canonical log binds the second build')
    collect([root/a[0] for a in PINS], RAW, work/'totals.txt')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--artifacts', type=Path, help='directory with both pinned standalone archives and canonical.zip')
    group.add_argument('--fresh', type=Path, help='directory with new producer outputs for row comparison')
    args = parser.parse_args()
    with TemporaryDirectory() as d:
        work=Path(d)
        totals=work/'totals.txt'
        if args.artifacts:
            artifacts(work, args.artifacts)
        elif args.fresh:
            collect([args.fresh], RAW, totals)
        else:
            totals.write_bytes((HERE/'totals.txt').read_bytes())
        require(totals.read_bytes()==(HERE/'totals.txt').read_bytes(), 'unexpected row totals')
        version=subprocess.check_output(['lean','--version'],text=True).strip()
        print(version)
        require('611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in version, 'Lean release')
        env=dict(os.environ,LEAN_PATH=str(work))
        audit=set()
        for mod in ['Machine','Preflight64','Guard','Image','Images','Proof','Caller','Loop','Controls','Totals']:
            folder = HERE.parent if mod in ('Machine','Preflight64') else HERE
            src=(folder/(mod+'.lean')).read_text()
            (work/(mod+'.lean')).write_text(src)
            job=subprocess.run(['lean','-j1','-s','65536','-o',mod+'.olean',mod+'.lean'],
                  cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            print(job.stdout,end='',flush=True)
            job.check_returncode()
            require('sorry' not in job.stdout and 'warning:' not in job.stdout,mod)
            for decl in re.findall(r'^#print axioms (\S+)',src,re.M):
                m=re.search(re.escape("'"+decl+"' depends on axioms: ")+r'\[([^\]]*)\]',job.stdout)
                require((m and set(m[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}) or
                        f"'{decl}' does not depend on any axioms" in job.stdout,decl)
                audit.add(decl)
        require(len(audit)==48 and sum(d.startswith('Renewal64.Elf.') for d in audit)==30,'audit size')
        print('PASS 48 declarations, 30 new ELF and caller results, standard axioms only')

        subprocess.run(['lean','-j1','-s','65536','--run','Totals.lean','totals.txt'],
                       cwd=work,env=env,check=True)

if __name__=='__main__':
    main()
