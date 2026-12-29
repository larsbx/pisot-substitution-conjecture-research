import pathlib,re,sys
expected={"Psc.IndexedRenewal."+n for n in ("fastRow_eq","mem_entries","index_injective","indexed_valid","checked_valid","checked_exact")}
expected.add("Accepted.exact")
actual={}
for p in sys.argv[1:]:
    s=pathlib.Path(p).read_text()
    for n,b in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s):
        if n in actual: raise ValueError("duplicate "+n)
        actual[n]={x.strip() for x in b.split(",") if x.strip()}
    for n in re.findall(r"'([^']+)' does not depend on any axioms",s):
        if n in actual: raise ValueError("duplicate "+n)
        actual[n]=set()
assert set(actual)==expected,(set(actual),expected)
assert all(v<={"propext","Classical.choice","Quot.sound"} for v in actual.values())
print("INDEXED_RENEWAL_STANDARD_ONLY_RECEIPTS",len(actual))
