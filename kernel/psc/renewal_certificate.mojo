"""Source-bound complete finite terminal BPA transcript.

The vendored bounded builder supplies the normalized carrier. Lift it to both
ordered orientations, reconstruct every literal row (including duplicate
children), and verify closure and reachability. The certificate concerns just
this substitution and these terminal-child seeds. A budget refusal is not a
certificate. The independent Python oracle reconstructs the transcript without
trusting the producer's graph. No arithmetic spectral hypothesis is needed.
"""

from std.collections import Dict
from finite_exact.checked_int import checked_add, checked_mul
from psc.bounded_bpa import build_bounded
from psc.bpa import sigma3, seed_states, inflate_pair, coincidence_boundaries, decompose
from psc.renewal import Diff3, strict_first_return_word
from psc.renewal_address import (
    build_renewal_address_tables, build_renewal_pair_census_state,
    certified_renewal_cut_from_state,
)
from psc.target_packet_report import ints_json
from psc.class_a_x_productivity import backwards
from psc.words import Pair


def _diff_json(d: Diff3) -> String:
    return ints_json([d.x, d.y, d.z])


struct RenewalReceipt(Copyable, Movable):
    var states: List[Pair]
    var norm_ids: List[Int]
    var orientations: List[Int]
    var roots: List[Int]
    var rows: List[List[Int]]
    var cuts: List[List[Int]]
    var address_lines: List[String]
    var depth: List[Int]
    var parent: List[Int]
    var ordinal: List[Int]
    var source_seed: List[Int]
    var coincidence_depth: List[Int]
    var max_length: Int
    var longest_id: Int
    var max_depth: Int
    var max_coincidence_depth: Int
    var nonproductive_count: Int
    var edge_count: Int
    var expansion_units: Int

    def __init__(out self):
        self.states = List[Pair]()
        self.norm_ids = List[Int]()
        self.orientations = List[Int]()
        self.roots = List[Int]()
        self.rows = List[List[Int]]()
        self.cuts = List[List[Int]]()
        self.address_lines = List[String]()
        self.depth = List[Int]()
        self.parent = List[Int]()
        self.ordinal = List[Int]()
        self.source_seed = List[Int]()
        self.coincidence_depth = List[Int]()
        self.max_length = 0
        self.longest_id = -1
        self.max_depth = 0
        self.max_coincidence_depth = -1
        self.nonproductive_count = 0
        self.edge_count = 0
        self.expansion_units = 0


def validate_source_revision(revision: String) raises:
    if revision.byte_length() != 40:
        raise Error("source revision must be a lowercase 40-digit git SHA")
    for ch in revision.codepoint_slices():
        var digit = String(ch)
        if not (("0" <= digit and digit <= "9") or ("a" <= digit and digit <= "f")):
            raise Error("source revision must be a lowercase 40-digit git SHA")


def validate_certificate_caps(state_cap: Int, length_cap: Int, expansion_cap: Int) raises:
    """The v1 serialized cap domain is exactly the positive eight-digit integers."""
    if state_cap <= 0 or length_cap <= 0 or expansion_cap <= 0:
        raise Error("renewal certificate budgets must be positive")
    if state_cap > 99999999 or length_cap > 99999999 or expansion_cap > 99999999:
        raise Error("renewal certificate budget outside v1 range")


def produce(sigma: List[List[Int]], state_cap: Int, length_cap: Int, expansion_cap: Int) raises -> RenewalReceipt:
    """Return only complete ordered support; all caps raise instead of emitting."""
    validate_certificate_caps(state_cap, length_cap, expansion_cap)
    # Validate before using the canonical (abort-on-malformed) ternary adapter.
    if len(sigma) != 3:
        raise Error("renewal certificate needs exactly three images")
    var max_image = 0
    for a in range(3):
        if len(sigma[a]) == 0:
            raise Error("erasing substitution")
        max_image = max(max_image, len(sigma[a]))
        for b in sigma[a]:
            if b < 0 or b >= 3:
                raise Error("invalid substitution letter")
    # Upper bound on a single materialized inflation in the borrowed builder.
    if checked_mul(length_cap, max_image) > expansion_cap:
        raise Error("single-expansion budget refused: no certificate")
    var bounded = build_bounded(sigma3(sigma), state_cap, length_cap)
    if not bounded.complete():
        raise Error("balanced-pair carrier budget exhausted: no certificate")
    var g = bounded.graph.copy()
    # Exact cost of the ordered orientation lift, before allocating its rows.
    # The borrowed normalized builder has already completed; this is not
    # a total resource limit on that earlier discovery process.
    var expected_expansion = 0
    for v in range(g.size()):
        ref p = g.states[v]
        if not p.is_coincidence():
            var expanded = 0
            for a in p.u:
                expanded = checked_add(expanded, len(sigma[a]))
            expected_expansion = checked_add(expected_expansion, checked_mul(2, expanded))
            if expected_expansion > expansion_cap:
                raise Error("ordered row replay budget exhausted: no certificate")
    var result = RenewalReceipt()
    var ids = Dict[String, Int]()
    for v in range(g.size()):
        var p = g.states[v].copy()
        if p.key() in ids:
            raise Error("duplicate normalized state")
        ids[p.key()] = len(result.states)
        result.states.append(p.copy())
        result.norm_ids.append(v)
        result.orientations.append(1)
        if not p.is_coincidence():
            var q = Pair(p.v, p.u)
            if q.key() in ids:
                raise Error("duplicate reversed state")
            ids[q.key()] = len(result.states)
            result.states.append(q^)
            result.norm_ids.append(v)
            result.orientations.append(-1)
    var seeds = seed_states()
    for p in seeds:
        var q = Pair(p.v, p.u)
        if p.key() not in ids or q.key() not in ids:
            raise Error("missing literal swap seed")
        result.roots.append(ids[p.key()])
        result.roots.append(ids[q.key()])

    # Check the ordered rows, retaining every ordinal even when child IDs
    # repeat. The quotient graph's rows alone lose orientation and cut data.
    var tables = build_renewal_address_tables(sigma, 1)
    for v in range(len(result.states)):
        var p = result.states[v].copy()
        var _checked = strict_first_return_word(p)
        if p.length() > result.max_length:
            result.max_length = p.length()
            result.longest_id = v
        var row = List[Int]()
        var bd = List[Int]()
        if not p.is_coincidence():
            var expanded = 0
            for a in p.u:
                expanded = checked_add(expanded, len(sigma[a]))
            result.expansion_units = checked_add(result.expansion_units, expanded)
            if result.expansion_units > expansion_cap:
                raise Error("ordered row replay budget exhausted: no certificate")
            var inflated = inflate_pair(sigma, p)
            if inflated.length() != expanded or len(inflated.v) != expanded:
                raise Error("literal inflation length mismatch")
            bd = coincidence_boundaries(inflated.u, inflated.v)
            if len(bd) < 2 or bd[0] != 0 or bd[len(bd)-1] != expanded:
                raise Error("incomplete zero-return boundaries")
            var children = decompose(inflated.u, inflated.v)
            if len(children) != len(bd)-1 or len(children) != len(g.adj[result.norm_ids[v]]):
                raise Error("literal and normalized row counts disagree")
            for j in range(len(children)):
                var key = children[j].key()
                if key not in ids:
                    raise Error("missing ordered target from finite carrier")
                var target = ids[key]
                if result.norm_ids[target] != g.adj[result.norm_ids[v]][j]:
                    raise Error("normalized target mismatch at actual ordinal")
                if children[j].length() != bd[j+1] - bd[j]:
                    raise Error("first-return cut length mismatch")
                row.append(target)
                result.edge_count = checked_add(result.edge_count, 1)
            # Bind each interior cut to an actual level-one occurrence on
            # both tracks; endpoints are preserved by the row span instead.
            var state = build_renewal_pair_census_state(tables, p)
            for j in range(1, len(bd)-1):
                var cut = certified_renewal_cut_from_state(state, bd[j])
                result.address_lines.append(
                    String('{"record":"cut","parent":') + String(v)
                    + ',"position":' + String(bd[j])
                    + ',"source_indices":' + ints_json([cut.top_source_index, cut.bottom_source_index])
                    + ',"source_index_delta":' + String(cut.address.source_index_delta)
                    + ',"source_defect":' + _diff_json(cut.address.source_defect)
                    + ',"top_digits":' + ints_json(cut.address.top_digits)
                    + ',"bottom_digits":' + ints_json(cut.address.bottom_digits)
                    + ',"scaled_defect":' + _diff_json(cut.address.scaled_defect)
                    + ',"correction":' + _diff_json(cut.address.correction) + '}'
                )
        elif len(g.adj[result.norm_ids[v]]) != 0:
            raise Error("terminal coincidence unexpectedly expanded")
        result.rows.append(row^)
        result.cuts.append(bd^)

    if result.expansion_units != expected_expansion:
        raise Error("ordered expansion preflight/replay mismatch")

    # Actual ordered discovery tree: parent and literal ordinal, giving
    # replayable provenance to the least-depth seed containing each state.
    var n = len(result.states)
    result.depth = List[Int](length=n, fill=-1)
    result.parent = List[Int](length=n, fill=-1)
    result.ordinal = List[Int](length=n, fill=-1)
    result.source_seed = List[Int](length=n, fill=-1)
    var queue = List[Int]()
    for a in result.roots:
        if result.depth[a] != -1:
            raise Error("duplicate swap seed")
        result.depth[a] = 0
        result.source_seed[a] = a
        queue.append(a)
    var cursor = 0
    while cursor < len(queue):
        var v = queue[cursor]
        cursor += 1
        for j in range(len(result.rows[v])):
            var w = result.rows[v][j]
            if result.depth[w] == -1:
                result.depth[w] = checked_add(result.depth[v], 1)
                result.parent[w] = v
                result.ordinal[w] = j
                result.source_seed[w] = result.source_seed[v]
                result.max_depth = max(result.max_depth, result.depth[w])
                queue.append(w)
    if len(queue) != n:
        raise Error("unreachable ordered state in supplied support")
    var diagonal = List[Int]()
    for v in range(n):
        if result.states[v].is_coincidence():
            diagonal.append(v)
    result.coincidence_depth = backwards(result.rows, diagonal)
    for rank in result.coincidence_depth:
        if rank < 0:
            result.nonproductive_count += 1
        else:
            result.max_coincidence_depth = max(result.max_coincidence_depth, rank)
    return result^


def emit(sigma: List[List[Int]], source_revision: String, state_cap: Int, length_cap: Int, expansion_cap: Int, receipt: RenewalReceipt) raises:
    """The producer has returned successfully: emit the full ordered transcript."""
    validate_source_revision(source_revision)
    validate_certificate_caps(state_cap, length_cap, expansion_cap)
    var sigma_json = String("[") + ints_json(sigma[0]) + "," + ints_json(sigma[1]) + "," + ints_json(sigma[2]) + "]"
    print(String('{"record":"header","schema":"psc-renewal-certificate-v1","scope":"one_literal_substitution_terminal_bpa","source_revision":"') + source_revision
          + '","sigma":' + sigma_json + ',"normalized_state_cap":' + String(state_cap)
          + ',"state_length_cap":' + String(length_cap) + ',"ordered_expansion_cap":' + String(expansion_cap)
          + ',"roots":' + ints_json(receipt.roots) + '}')
    for v in range(len(receipt.states)):
        var word = strict_first_return_word(receipt.states[v])
        print(String('{"record":"state","id":') + String(v) + ',"normalized_id":' + String(receipt.norm_ids[v])
              + ',"orientation":' + String(receipt.orientations[v])
              + ',"top":' + ints_json(receipt.states[v].u) + ',"bottom":' + ints_json(receipt.states[v].v)
              + ',"labels":' + ints_json(word.labels) + ',"prefix_defect":' + ints_json(word.path)
              + ',"discovery_depth":' + String(receipt.depth[v]) + ',"discovery_parent":' + String(receipt.parent[v])
              + ',"discovery_ordinal":' + String(receipt.ordinal[v]) + ',"seed":' + String(receipt.source_seed[v])
              + ',"coincidence_depth":' + String(receipt.coincidence_depth[v]) + '}')
        for j in range(len(receipt.rows[v])):
            print(String('{"record":"edge","parent":') + String(v) + ',"ordinal":' + String(j)
                  + ',"child":' + String(receipt.rows[v][j]) + ',"span":' + ints_json([receipt.cuts[v][j], receipt.cuts[v][j+1]]) + '}')
    for line in receipt.address_lines:
        print(line)
    print(String('{"record":"summary","ordered_state_count":') + String(len(receipt.states))
          + ',"edge_count":' + String(receipt.edge_count) + ',"cut_count":' + String(len(receipt.address_lines))
          + ',"max_first_return_length":' + String(receipt.max_length) + ',"longest_state":' + String(receipt.longest_id)
          + ',"max_discovery_depth":' + String(receipt.max_depth) + ',"max_coincidence_depth":' + String(receipt.max_coincidence_depth)
          + ',"nonproductive_count":' + String(receipt.nonproductive_count) + ',"ordered_expansion_units":' + String(receipt.expansion_units)
          + '}')
