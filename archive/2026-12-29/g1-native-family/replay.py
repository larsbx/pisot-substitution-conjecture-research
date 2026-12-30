"""Replay in a clean directory with Lean and Mathlib 4.36.0 in the environment."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from fixtures import packet_controls

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / 'pins.json').read_text())
NEW = 'Root NativeDigits NativeGeometry NativeCover NativeSize ProducerBudget QueueMarker Refusal BoundedRows Expansion Canonical Determinism PacketWire'.split()
FAMILY = 'Family Proof Literal Bridge Words Signs Result Geometry Exact Controls Witness K1 K2 K3 K4'.split()
DECODERS = {'ReplayIndexed': 'IndexedDecoder', 'ReplayMarks': 'MarkedDecoder', 'ReplayRaw': 'RawDecoder', 'ReplayPacket': 'PacketDecoder'}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def pinned(root, path, sha):
    b = (root / path).read_bytes()
    if hashlib.sha1(b'blob %d\0' % len(b) + b).hexdigest() != sha:
        sys.exit('source drift: ' + path)
    return b


def prepare(root, out):
    modules = []
    for name, (path, sha) in PINS['sources'].items():
        b = pinned(root, path, sha)
        if not path.endswith('.lean'):
            continue
        if name in ('RenewalReflection', 'PacketLengthBound'):
            if b.count(b'| h n ih =>') != 2 or b'| ind n ih =>' in b:
                sys.exit('unexpected strong induction sites in ' + name)
            c = b.replace(b'| h n ih =>', b'| ind n ih =>')
            if c.replace(b'| ind n ih =>', b'| h n ih =>') != b:
                sys.exit('irreversible adaptation')
            b = c
        if name in DECODERS:
            sep = b'\ndef main (args : List String)'
            if b.count(sep) != 1:
                sys.exit('unexpected entry point in ' + path)
            b = b.split(sep)[0] + b'\n'
            if name == 'ReplayPacket':
                b = b.replace(b'import DecodeRenewal', b'import Lean.Data.Json\nnamespace Psc.PacketProjection')
                b += b'end Psc.PacketProjection\n'
            name = DECODERS[name]
        f = out / (name.replace('.', '/') + '.lean')
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_bytes(b)
        if name != 'ReplayLong':
            modules.append(name)
    for name in NEW + ['ReplayCanonical', 'ReplayWire']:
        f = name + '.lean'
        (out / f).write_bytes((HERE / f).read_bytes())
    print('PINNED', len(PINS['sources']), PINS['base'], flush=True)
    return modules + NEW


def audit(out):
    names = []
    for module in FAMILY + NEW:
        s = (out / (module + '.lean')).read_text()
        if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', re.sub(r'/-.*?-/|--[^\n]*', '', s, flags=re.S)):
            sys.exit('proof shortcut in ' + module)
        ns = re.search(r'^namespace (\S+)', s, re.M)[1]
        names.extend(ns + '.' + d for d in re.findall(r'^theorem ([\w.]+)', s, re.M))
    names += ['Psc.RenewalPacketBound.actual_length_bound', 'Psc.RenewalFIFO.run_complete',
              'Psc.RenewalFIFO.exact_dequeue_budget', 'Psc.IndexedRenewal.checked_exact',
              'Psc.FastRenewal.replay_from_seed', 'Psc.SerializedRenewal.AcceptedFull.carrier_exact']
    script = 'import NativeSize\nimport Expansion\nimport BoundedRows\nimport Refusal\nimport Determinism\nimport Witness\n'
    names += ['Psc.PacketProjection.AcceptedProjection.' + n for n in
              ('length_sound','enumeration_sound','selected_hit_sound')]
    names += ['Psc.RenewalPacketReflection.' + n for n in
              ('check_sound','classify_sound','root_exists','exact_scaling','sign_sound')]
    script += 'import PacketWire\n'
    script += ''.join('#print axioms ' + n + '\n' for n in names)
    (out / 'Audit.lean').write_text(script)
    return names


def receipts(names, log):
    seen = []
    for line in log.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
        if not m or (m[2] and set(m[2].split(', ')) - ALLOWED):
            sys.exit('unexpected receipt ' + line)
        seen.append(m[1])
    if seen != names or len(set(names)) != len(names):
        sys.exit('missing or duplicate declarations')
    print('PASS', len(names), 'recursive axiom receipts, standard only')


def combine(out):
    scripts = "NativeCover NativeSize ProducerBudget QueueMarker Refusal Expansion BoundedRows FastRenewal IndexedRenewal MarkedCutReflection IndexedCuts IndexedDecoder MarkedDecoder SerializedFields RawDecoder Canonical Determinism PacketPremiseReflection FieldInterval ClassifierBinding ScalingBinding Composition RootCertificate PacketDecoder PacketWire".split()
    body = ['import NativeGeometry','import PacketLengthBound','import Exact','import Witness','import FIFOCompleteness','import Lean.Data.Json','import Std.Data.HashMap','']
    for name in scripts:
        data=(out / Path(name+'.lean')).read_text()
        body += ['section', '-- '+name]+[line for line in data.splitlines() if not line.startswith('import ')]+['end','']
    for f in ('ReplayLong','ReplayCanonical','ReplayWire'):
        data=(out / Path(f+'.lean')).read_text()
        body+=['namespace '+f]+[line for line in data.splitlines() if not line.startswith('import ')]+['end '+f,'']
    body += ['#eval IO.println "BEGIN AUDIT"']
    body += [line for line in (out / Path('Audit.lean')).read_text().splitlines() if not line.startswith('import ')]
    body += ['#eval IO.println "END AUDIT"']
    body+=['def main (args : List String) : IO UInt32 := do','  let _ ← ReplayLong.main ["long"]','  let _ ← ReplayCanonical.main args','  ReplayWire.main ["packet"]']
    (out / Path('All.lean')).write_text('\n'.join(body)+'\n')
    return scripts


def replay(root, out, batch):
    ver = subprocess.check_output(['lean', '--version'], text=True)
    print(ver, end='')
    if '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' not in ver:
        sys.exit('expected Lean 4.36.0 release')
    modules = prepare(root, out)
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join([str(out)] + [str(Path(x).resolve()) for x in
        env.get('LEAN_PATH', '').split(os.pathsep) if x])

    def lean(*args):
        p = subprocess.run(['lean', '-j2', '-s', '65536', *args], cwd=out, env=env,
                           text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(p.stdout, end='', flush=True)
        p.check_returncode()
        if 'sorryAx' in p.stdout or 'declaration uses ' + chr(96) + 'sorry' in p.stdout:
            sys.exit('incomplete proof')
        return p.stdout

    names = audit(out)
    embedded = combine(out) if batch else []
    for name in modules:
        if name in embedded:
            continue
        path = name.replace('.', '/')
        print('BUILD', name, flush=True)
        lean('-o', path + '.olean', path + '.lean')
    if not batch:
        receipts(names, lean('Audit.lean'))
    subprocess.run([sys.executable, root / PINS['sources']['controls.py'][0], root, out / 'long'], check=True)
    if not batch:
        lean('--run', 'ReplayLong.lean', 'long')
    subprocess.run([sys.executable, HERE / 'fixtures.py', root, out / 'fx', PINS['base']], check=True)
    packet_dir = (root / PINS['sources']['trib.json'][0]).parent
    packet_controls(packet_dir, out / 'packet')
    subprocess.run([sys.executable, root / PINS['sources']['exact_controls.py'][0], packet_dir], check=True)
    if batch:
        log = lean('--run', 'All.lean', 'fx', PINS['base'])
        receipts(names, log.split('BEGIN AUDIT\n')[1].split('END AUDIT')[0])
    else:
        lean('--run', 'ReplayCanonical.lean', 'fx', PINS['base'])
        lean('--run', 'ReplayWire.lean', 'packet')


if __name__ == '__main__':
    if len(sys.argv) not in (2,3) or (len(sys.argv) == 3 and sys.argv[2] != "--batch") or not __debug__:
        sys.exit('python3 replay.py /absolute/path/to/psc [--batch]')
    with tempfile.TemporaryDirectory() as tmp:
        replay(Path(sys.argv[1]).resolve(), Path(tmp), len(sys.argv) == 3)
