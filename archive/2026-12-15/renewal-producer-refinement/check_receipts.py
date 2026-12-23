import pathlib,re,sys
names=("normalize_eq_or_swap","normalize_swap","normalize_idem","terminalRow_swap","normRow_swap","normRow_normalize","native_swap","native_normalize","norm_step","normalized_of_native","normalized_native","normalized_fixed","normalizedCarrier_eq","ordered_lift_exact","normalized_finite","work_liftPair","work_lift_exact","expansion_cap_iff")
expected={"Psc.RenewalProducerRefinement."+n for n in names}
actual={}
s=pathlib.Path(sys.argv[1]).read_text()
for n,b in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s):
    assert n not in actual
    actual[n]={x.strip() for x in b.split(",") if x.strip()}
for n in re.findall(r"'([^']+)' does not depend on any axioms",s):
    assert n not in actual
    actual[n]=set()
assert set(actual)==expected,(set(actual),expected)
assert all(v<={"propext","Classical.choice","Quot.sound"} for v in actual.values())
print("RENEWAL_PRODUCER_REFINEMENT_STANDARD_ONLY_RECEIPTS",len(actual))
