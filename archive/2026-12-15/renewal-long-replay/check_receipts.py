import pathlib, re, sys
expected = {"Psc.FastRenewal."+n for n in ("count_cons","count_reverse","count_eq_iff_perm","fastAux_eq","fastRed_eq","step_sound","replay_mem","replay_from_seed")}
expected.add("CheckedWitness.exactReach")
actual = {}
for path in sys.argv[1:]:
    s = pathlib.Path(path).read_text()
    for n, deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s):
        assert n not in actual
        actual[n] = set(x.strip() for x in deps.split(",") if x.strip())
    for n in re.findall(r"'([^']+)' does not depend on any axioms",s):
        assert n not in actual
        actual[n] = set()
assert set(actual)==expected,(set(actual),expected)
assert all(v <= {"propext","Classical.choice","Quot.sound"} for v in actual.values())
print("LONG_NATIVE_STANDARD_ONLY_RECEIPTS",len(actual))
