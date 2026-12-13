# PSC #46: exact packet-premise reflection

The independent source of this follow-up is #726 head
ff1f41db73dfd17a0b62bd157fa9945ec8b38761, with #721/#725 sources pinned at
739ac6fdefaed41c42ed435ae86f10ea9f691a39 and
50113f2a02e14edd4bc5a9573eb54ec2651405a9. Target main inspected at
866aa58b91a2b2db1c7e3c5633c982be87387505 after #727. The latter changed
Cyclicity's closed-index proof but not its public definitions. The hosted
workflow rebuilds current native sources afresh and compiles the immutable
upstream proof sources, rather than trusting cached objects.

## Scope

The finite projection decoder retains proof fields for the rational bracket,
positive power-basis coefficients, literal word scaling, complete packet
cover and primitive power. The real root is obtained by IVT, not provided by
the serializer. Interval arithmetic refuses unknown signs, including
uncertified zero; literal positions use native mark and affine residual
definitions. Strict descent to integral labelled diagonals is checked.
The root and geometry adapter composes the length, complete enumeration
and selected-hit bounds with those finite premises.

The checker rederives literal edges and seeds, rather than trusting the
serialized rows or seed IDs. Those redundant metadata fields are checked
by the independent Python checker; acceptance of the mathematical
projection alone is not a proof of every metadata byte or producer provenance.
The independent checker uses fractions, coefficient scaling and literal
position reconstruction, and rejects eight mutations. The Lean mutation
suite targets the proof-bearing projection separately, including omitted
actual packets, false ranks, boundary packets, an empty carrier, root and
length coefficients, budget and primitive exponent.

The two retained fixtures (source bytes from #726) have
147 packets / D=6 / K=2 / L=131072 and
31 packets / D=4 / K=3 / L=256. The enumeration bounds are theorems,
not requests to allocate the full exponentially sized word universe.

## Acceptance

Require the exact-head workflow, standard-only recursive receipt allowlist,
positive and negative replay, upstream #721/#725/#726 acceptance and all
applicable repository checks before merging. The local cached Lean replay
is not a fresh current-main native build. An accepted finite certificate
does not establish an all-input producer, unrestricted closure of #46,
a hull conjugacy, or any new stationary theorem. No claim-bank promotion.

## Hosted replay root repair (2026-12-13)

The upstream #721 and #725 native builds completed, but their archive
replays stopped before elaboration because the archived source was outside
the default Lean package root (Actions runs 49051748123 and 49057778100).
This workflow had the same out-of-root invocation. Set `--root` explicitly
to the recovered upstream directory for those immutable sources, and to
the packet-premise archive directory for the local sources and the replay
entry point. This preserves flat module names and the same source bytes,
source pins, proof obligations, fixtures, and receipt allowlist. Also bind
checkout HEAD explicitly to the event and retain the tested revision/tree
with the hosted logs. No native build, refusal, or upstream acceptance gate
is relaxed.

## Main reconciliation after #729 (2026-12-13)

Main advanced to `da0b8fabd0f3655d2ddf92acd2fca9fb1052ef9d`
with the independent intermediate-correspondence #729 archive and
workflow. No native dependency sources changed. The immutable #721,
#725 and #726 proof-source pins and exact fixture bytes are preserved.
The previous repaired head `8ffaca8623064e0974b5488c0ba549e6fac7daea`
passed the full dedicated hosted native rebuild, the fifteen named
standard-only recursive receipts, both positive fixtures, eight Lean
refusals and independent exact controls (run 49096399206). See
`receipts/hosted-8ffaca8.md` for the historical receipt. Route preflight
refused that head because the target moved. Both append-only ledger
extensions and the new main files are retained; the current-target route
receipt is refreshed. Fresh exact-head checks and actual upstream
acceptance are still required before merge.
