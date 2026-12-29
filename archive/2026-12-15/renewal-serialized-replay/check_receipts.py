import pathlib,re,sys
expected={"Psc.SerializedRenewal.cachedPath_eq",*("Psc.SerializedRenewal.AcceptedFull."+n for n in ("native_paths","normalized_layout","resource_bounds","summary_exact","carrier_exact"))}
actual={}
s=pathlib.Path(sys.argv[1]).read_text()
for n,b in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s):
    assert n not in actual
    actual[n]={v.strip() for v in b.split(",") if v.strip()}
for n in re.findall(r"'([^']+)' does not depend on any axioms",s):
    assert n not in actual
    actual[n]=set()
assert set(actual)==expected,(set(actual),expected)
assert all(v<={"propext","Classical.choice","Quot.sound"} for v in actual.values())
print("SERIALIZED_RENEWAL_STANDARD_ONLY_RECEIPTS",len(actual))
