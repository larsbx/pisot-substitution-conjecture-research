"""Isolated PSC #44 replay with exact module and receipt locks."""
from pathlib import Path
import hashlib,json,os,re,subprocess,sys,concurrent.futures
ROOT=Path(__file__).resolve().parent
LOCK=json.loads((ROOT/'lock.json').read_text())
PSC = '524c41fa4ced0cb2951faa54dccf8d5a879ffd26'
PL = 'c563da3cfb34c6d5f92a43ef54308b0029b3ff4e'
AXIOMS = {'propext','Classical.choice','Quot.sound'}
PREFIX = 'Psc.ExternalP02.'

def require(ok, msg):
    if not ok: raise ValueError(msg)

def git(root, *args):
    return subprocess.check_output(['git','-C',str(root),*args],text=True).strip()

def blob(data):
    return hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()

def checked_bytes(data, expected, label):
    require(blob(data)==expected, 'source pin drift: '+label)
    return data

def tracked(root, path, pin=None):
    data=(root/path).read_bytes()
    actual=git(root,'rev-parse','HEAD:'+path)
    require(pin is None or actual==pin,'tree pin drift: '+path)
    return checked_bytes(data,actual,path)

def audit_names(src):
    names=re.findall(r'^#print axioms ([\w.]+)$',src,re.M)
    require(len(names)==len(set(names))>0,'duplicate/missing audit declarations')
    return set(names)

def audit(log, expected):
    rows={}
    for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log,re.S):
        require(name not in rows,'duplicate receipt: '+name)
        rows[name]=sorted(x.strip() for x in body.split(',') if x.strip())
    for name in re.findall(r"'([^']+)' does not depend on any axioms",log):
        require(name not in rows,'duplicate receipt: '+name)
        rows[name]=[]
    require(set(rows)==set(expected),'missing or unrelated receipt')
    for name, deps in rows.items():
        require(set(deps)<=AXIOMS,'unapproved axiom: '+name)
    return rows

def check_source(source, expected):
    require(audit_names(source)==expected,'audit surface drift')
    require(not re.search(r'^\s*(?:axiom|opaque)\s|\b(?:sorry|admit|sorryAx|native_decide)\b',source,re.M),'proof bypass')

def candidate_bytes(root):
    out={}
    for name,m in LOCK.items():
        if not m['path'].startswith('work/'): continue
        b=(root/(name+'.lean')).read_bytes()
        require(hashlib.sha256(b).hexdigest()==m['sha256'],'source drift: '+name)
        check_source(b.decode(),set(m['audit']))
        out[name]=b
    return out

def collect(directory):
    rows={}
    for name,m in LOCK.items():
        if not m['audit']: continue
        log=(directory/(name+'.log')).read_text()
        require('error:' not in log and 'error(' not in log and 'sorry' not in log,'invalid log')
        subset=audit(log,m['audit'])
        require(not rows.keys() & subset.keys(),'duplicate endpoint')
        rows.update(subset)
    require(len(rows)==51,'incomplete audit')
    return rows

def stage(psc,pl,out):
    require(not out.exists(),'fresh output required')
    head=git(psc,'rev-parse','HEAD')
    require(head==os.environ.get('EXPECTED_HEAD',head) and git(pl,'rev-parse','HEAD')==PL,'wrong revision')
    if head!=PSC:
        require(ROOT == psc/'archive/2026-12-16/p02','wrong checkout')
        for file in [*ROOT.glob('*.lean'),ROOT/'lock.json',ROOT/'lean436.patch',ROOT/'replay.py']:
            tracked(psc,str(file.relative_to(psc)))
    version=subprocess.check_output(['lean','--version'],text=True)
    require('611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in version,'wrong Lean')
    out.mkdir(parents=True)
    candidates=candidate_bytes(ROOT)
    src=out/'src';obj=out/'obj';obj.mkdir()
    for n,m in LOCK.items():
        kind,path=m['path'].split('/',1)
        if kind=='work':b=candidates[n]
        else:b=subprocess.check_output(['git','-C',psc if kind=='repo' else pl,'show','HEAD:'+path])
        f=src/m['path'];f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(b)
    subprocess.run(['patch','-p1','--fuzz=0','-i',ROOT/'lean436.patch'],cwd=src/'repo',check=True)
    for n,m in LOCK.items():
        require(hashlib.sha256((src/m['path']).read_bytes()).hexdigest()==m['sha256'],'pin mismatch '+n)
    return src,obj

def main(psc,pl,out):
    src,obj=stage(psc,pl,out)
    manifest=json.loads(tracked(pl,'lake-manifest.json','e479ef2b019d18bfda3b7efaea7d97f769c189a6'))
    paths=[str(obj)]
    for p in manifest['packages']:
        pkg=pl/'.lake/packages'/p['name'].strip('«»')
        require(git(pkg,'rev-parse','HEAD')==p['rev'],'dependency drift')
        require(not git(pkg,'status','--porcelain','--untracked-files=no'),'dirty dependency')
        paths.append(str(pkg/'.lake/build/lib/lean'))
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(paths))
    def build(n):
        f=src/LOCK[n]['path']; target=obj/(n.replace('.','/')+'.olean')
        target.parent.mkdir(parents=True,exist_ok=True)
        with (out/(n+'.log')).open('w') as log:
            subprocess.run(['lean','-j2','-R',str(f)[:-len(n)-6],'-o',target,f],env=env,cwd=out,
                stdout=log,stderr=subprocess.STDOUT,check=True)
        print(n,flush=True)
    done=set()
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        while len(done)<len(LOCK):
            batch=[n for n,m in LOCK.items() if n not in done and set(m['requires'])<=done]
            require(batch,'import cycle')
            list(pool.map(build,batch));done.update(batch)
    rows=collect(out)
    final='PaperLibNativeConclusion'
    probe=out/'Reaudit.lean'
    probe.write_text('import '+final+'\n#check Psc.ExternalP02.stationary_native_pair\n'+''.join('#print axioms '+n+'\n' for n in rows))
    with (out/'Reaudit.log').open('w') as log:
        subprocess.run(['lean',probe],env=env,cwd=out,stdout=log,stderr=subprocess.STDOUT,check=True)
    require(audit((out/'Reaudit.log').read_text(),rows)==rows,'imported audit mismatch')
    with (out/'checker.log').open('w') as log:
        for n,m in LOCK.items():
            if m['audit']:
                subprocess.run(['leanchecker','-v',n],env=env,cwd=out,stdout=log,stderr=subprocess.STDOUT,check=True)
    (out/'receipts.json').write_text(json.dumps(dict(psc=git(psc,'rev-parse','HEAD'),paperlib=PL,receipts=rows),indent=2))
    print('P02 verified',len(done),'modules,',len(rows),'receipts')
if __name__=='__main__':main(*(Path(a).resolve() for a in sys.argv[1:]))
