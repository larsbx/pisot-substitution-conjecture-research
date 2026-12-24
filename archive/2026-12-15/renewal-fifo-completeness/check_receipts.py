import pathlib,re,sys
names=("root_iff","root_native","child_native","initial_inv","skip_inv","visit_inv","run_sound","finished_exact","run_exact","run_complete","sufficient_caps","stableUnseen_append","duplicate_pop_stutter","fresh_pop_simulation","counted_accounting","run_counted","exact_dequeue_budget","stableUnseen_union","counted_enqueue_trace","successful_enqueue_trace")
expected={"Psc.RenewalFIFO."+n for n in names}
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
print("FIFO_STANDARD_ONLY_RECEIPTS",len(actual))
