"""Produce a versioned ordered renewal certificate for one literal substitution."""
from std.sys import argv
from psc.renewal_certificate import produce, emit, validate_source_revision


def parse_sigma(value: String) raises -> List[List[Int]]:
    var sigma = List[List[Int]]()
    for text in value.split("/"):
        var w = List[Int]()
        for ch in text.codepoint_slices():
            var digit = String(ch)
            if digit != "0" and digit != "1" and digit != "2":
                raise Error("sigma images contain only digits 0..2")
            w.append(atol(digit))
        if len(w) == 0:
            raise Error("empty substitution image")
        sigma.append(w^)
    if len(sigma) != 3:
        raise Error("supply exactly three slash-separated images")
    return sigma^


def parse_budget(text: String) raises -> Int:
    if text.byte_length() == 0 or text.byte_length() > 8:
        raise Error("invalid positive budget")
    for ch in text.codepoint_slices():
        var digit = String(ch)
        if digit < "0" or digit > "9":
            raise Error("invalid positive budget")
    var n = atol(text)
    if n <= 0:
        raise Error("budget must be positive")
    return n


def main() raises:
    var args = argv()
    if len(args) == 2 and args[1] == "--help":
        print("renewal_certificate.mojo SIGMA SOURCE_SHA [NORMALIZED_STATES LENGTH ORDERED_EXPANSION_UNITS]")
        print("All budgets positive; a refusal produces no complete certificate.")
        return
    if len(args) != 3 and len(args) != 6:
        raise Error("expected literal sigma, full checkout SHA, and optionally three budgets")
    var sigma = parse_sigma(args[1])
    var source = String(args[2])
    validate_source_revision(source)
    var states = 20000
    var length = 100000
    var expansion = 20000000
    if len(args) == 6:
        states = parse_budget(args[3])
        length = parse_budget(args[4])
        expansion = parse_budget(args[5])
    var receipt = produce(sigma, states, length, expansion)
    emit(sigma, source, states, length, expansion, receipt)
