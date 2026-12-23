import pathlib,re,sys
expected={"Psc.IndexedCuts."+n for n in ("ofFn_add","asFn_ofFn","ofFn_injective","plus_assoc","advance_nil","advance_append","scan_at","atStat_table","address_sound","cachedResidual_eq","cut_sound","cachedPositions_eq","row_sound","row_complete","AcceptedMarks.reachable_complete")}
actual={}
for p in sys.argv[1:]:
    s=pathlib.Path(p).read_text()
    for n,b in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s):
        assert n not in actual
        actual[n]={v.strip() for v in b.split(",") if v.strip()}
    for n in re.findall(r"'([^']+)' does not depend on any axioms",s):
        assert n not in actual
        actual[n]=set()
assert set(actual)==expected,(set(actual),expected)
assert all(v<={"propext","Classical.choice","Quot.sound"} for v in actual.values())
print("INDEXED_MARKED_STANDARD_ONLY_RECEIPTS",len(actual))
