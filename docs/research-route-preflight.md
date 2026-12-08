# Repository-first research route preflight

Before proposing or implementing any new mathematical route, substantially changing an existing route, or initiating a theorem-facing diagnostic, consult the current repository as a whole. This internal stop/go gate precedes the independent targeted literature gate in AGENTS.md. It applies equally to canonical work and research archives.

1. Fetch the current target (normally main), pin its full SHA and check open PRs/issues and recent merges, including competing, failed and replaced work.
2. Search the entire tracked tree using several theorem names and equivalent formulations. Start with README, proof ladder, research roadmap, claim/source map, proof bank, mathematical-object catalogue and side-notes ledger. Read relevant canonical source, archives/receipts, controls, kernels, oracles and tests. A search hit or green badge is not proof.
3. Before implementation record a version-1 JSON receipt under docs/route-preflights/. State the baseline, target, scoped affected paths, search terms, findings from all five source groups, concurrent-work review, disposition (reuse/extend/redirect/new/repair/stop), reason, reusable endpoints, exact missing lemma, controls, acceptance and evidence boundary. For repairs, explain the reuse decision. If access is blocked, stop novel work or report the limitation rather than fabricate a receipt.
4. Reuse canonical contracts and Mojo implementations; coordinate or redirect parallel work. Update relevant roadmap/status notes without hand-editing generated artifacts. Complete the separate primary-literature review before novel theorem-facing implementation.

## Hook and CI

```sh
git fetch origin main
python3 tools/route_preflight.py scan --base origin/main "StrictSystem" "unit resonance"
# Read matches, inspect PRs/issues, record consultation, then work.
python3 tools/route_preflight.py check --base origin/main --index
# Optional local Git hook, only if not replacing an existing configuration:
git config --local core.hooksPath .githooks
```

If core.hooksPath is already configured, integrate the supplied pre-commit command into that hook instead of overwriting it. The local hook checks staged bytes against the local origin/main tracking ref; it never fetches or rewrites commits. Refresh/rebase and update the consultation if main has advanced. The separate Route preflight PR workflow checks the actual target SHA and committed receipt against changed research paths (including archive), even when the existing show-your-work gate excludes archives. Existing verification layers, estate-generated templates and vendored packages remain unchanged. Configure the new workflow as a required check in repository rules if hard merge enforcement is desired; installing a local hook or adding a workflow does not itself change branch protection.

The receipt is conservatively required for all changed research paths, including documentation-only route changes and regression repairs. Scope entries must be exact paths or specific directory prefixes ending in slash, not entire research roots. Source anchors must occur in files at the pinned base; the receipt must be added or changed with the proposed work. The check refuses stale base, missing source/anchor, missing fields or coverage. It checks documentation of consultation, not the mathematical correctness or thoroughness of the review, truth of human/agent assertions, external search completeness, or the temporal order of thought. First consultation is normative even for uncommitted work.

Python is governance tooling here, not a mathematical kernel. Run deterministic synthetic Git-repository tests with python3 tools/test_route_preflight.py. See the [worked C4 audit](c4-unit-frontier-and-endpoint-audit-2026-12-08.md) and its receipt. Existing evidence and claim-governance policies remain in force.
