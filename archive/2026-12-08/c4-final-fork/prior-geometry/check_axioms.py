import pathlib, re, sys
audit, log = map(pathlib.Path, sys.argv[1:])
expected = set(re.findall(r'^#print axioms (\S+)$', audit.read_text(), re.M))
raw = log.read_text()
if re.search(r'sorryAx|error:|error\(lean\.|declaration uses .sorry.', raw):
    raise SystemExit("forbidden diagnostic")
pattern = r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
seen = {}
for m in re.finditer(pattern, raw):
    name, values = m.groups()
    if name not in expected or name in seen:
        raise SystemExit(f"unexpected or repeated endpoint {name}")
    axs = {v.strip() for v in (values or "").split(",") if v.strip()}
    if axs - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"forbidden axioms {name}: {axs}")
    seen[name] = axs
if seen.keys() != expected:
    raise SystemExit(f"missing endpoints {expected - seen.keys()}")
if re.sub(pattern, "", raw).strip():
    raise SystemExit("unexpected audit output")
print(f"VERIFIED_ENDPOINTS {len(seen)}")
