from pathlib import Path
body = ['import FIFOCompleteness','import PacketLengthBound','import Lean.Data.Json','import Std.Data.HashMap']
for name in 'FastRenewal IndexedRenewal MarkedCutReflection IndexedCuts IndexedDecoder MarkedDecoder SerializedFields RawDecoder Canonical ProducerBudget'.split():
    body += ['section', '-- '+name]+[s for s in Path(name+'.lean').read_text().splitlines() if not s.startswith('import ')]+['end','']
Path('ObservedBase.lean').write_text('\n'.join(body)+'\n')
