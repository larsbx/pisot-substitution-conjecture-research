import json
from contextlib import nullcontext
from zipfile import ZipFile

def rows(z, name):
    with z.open(name+'.jsonl') as file:
        header=json.loads(file.readline())
        sigma=header['sigma']
        length=header['state_length_cap']
        width=max(map(len,sigma))
        cap=header['ordered_expansion_cap']
        if not (0 < length <= 99999999 and 0 < width and length*width <= cap <= 99999999):
            raise ValueError('bad single-expansion cap')
        totals=[]
        norm=0
        pending=None
        for raw in file:
            if not raw.startswith(b'{"record":"state",'):
                continue
            state=json.loads(raw)
            top=state['top']
            bot=state['bottom']
            k=state['normalized_id']
            if state['orientation']==-1:
                if pending!=(k,top,bot):
                    raise ValueError('orientation')
                pending=None
                continue
            if pending is not None or k!=norm or state['orientation']!=1:
                raise ValueError('pair order')
            norm+=1
            if top==bot and len(top)==1:
                continue
            if not 0<len(top)==len(bot)<=length:
                raise ValueError('track length')
            a=sum(len(sigma[x]) for x in top)
            b=sum(len(sigma[x]) for x in bot)
            if a!=b or a>length*width:
                raise ValueError('inflated length')
            totals.append(a)
            pending=(k,bot,top)
        summary=json.loads(z.read(name+'.summary'))
        final=summary['ordered_expansion_units']
        if pending is not None or norm+len(totals)!=summary['ordered_state_count'] or 2*sum(totals)!=final:
            raise ValueError('summary')
        return [name,length,width,cap,final,*totals]

class Directory:
    def __init__(self, path):
        self.path = path

    def open(self, name):
        return (self.path/name).open('rb')

    def read(self, name):
        return (self.path/name).read_bytes()


def collect(inputs, names, path):
    cases = None
    for file in inputs:
        with (nullcontext(Directory(file)) if file.is_dir() else ZipFile(file)) as z:
            current = [rows(z, name) for name in names]
            if cases is not None and current != cases:
                raise ValueError('cross-build lengths')
            cases = current
            original = next(case for case in cases if case[0] == '1_0112_001')
            exact = [53, 4, 5764, *original[4:]]
            if rows(z, 'exact')[1:] != exact:
                raise ValueError('exact-cap rows')
    lines = [' '.join(map(str, r)) for r in cases]
    lines.append(' '.join(map(str, ['1_0112_001', *exact])))
    path.write_text('\n'.join(lines) + '\n')
