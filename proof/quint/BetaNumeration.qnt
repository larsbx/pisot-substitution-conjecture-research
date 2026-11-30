// Independent finite models for the beta-numeration route.
// Elements of Z[sqrt D] are compared exactly through the integer sign of
// u + v*sqrt(D); no floating point or Lean expression is imported.
// Quantified tests enumerate their entire stated finite domains. They are
// finite-domain evidence for the stated boxes and parameters, not universal
// theorems; the universal statements are the Lean modules cited in
// docs/beta-numeration-quint-2026-11-28.md.
module BetaNumerationDefinitions {
  // Sign of u + v*sqrt(D) for D > 0.
  pure def sgn(u: int, v: int, d: int): int =
    if (u >= 0 and v >= 0) (if (u == 0 and v == 0) 0 else 1)
    else if (u <= 0 and v <= 0) -1
    else if (u > 0) (if (u * u > d * v * v) 1 else if (u * u == d * v * v) 0 else -1)
    else (if (u * u > d * v * v) -1 else if (u * u == d * v * v) 0 else 1)

  pure def pairs(lo: int, hi: int): Set[(int, int)] =
    lo.to(hi).fold(Set(), (acc, a) => acc.union(lo.to(hi).map(b => (a, b))))

  pure def closure(step: ((int, int)) => Set[(int, int)], seeds: Set[(int, int)], rounds: int):
      Set[(int, int)] =
    range(0, rounds).foldl(seeds, (known, _) =>
      known.union(known.fold(Set(), (acc, p) => acc.union(step(p)))))

  // ---- Golden base: y = a + b*phi, phi = (1 + sqrt 5)/2, 2y = (2a + b) + b*sqrt 5.
  pure def gNonneg(a: int, b: int): bool = sgn(2 * a + b, b, 5) >= 0
  // 0 <= y <= phi, with phi - y = -a + (1 - b)*phi.
  pure def gInRange(p: (int, int)): bool = gNonneg(p._1, p._2) and gNonneg(-p._1, 1 - p._2)
  // Conjugate c = a + b*(1 - phi) = (a + b) - b*phi; |c| <= phi^2 = 1 + phi.
  pure def gConjSmall(p: (int, int)): bool = all {
    gNonneg(1 - (p._1 + p._2), 1 + p._2),
    gNonneg(1 + p._1 + p._2, 1 - p._2),
  }
  pure val gBox: Set[(int, int)] = pairs(-4, 4)
  pure val gPoints: Set[(int, int)] = gBox.filter(p => gInRange(p))
  // Remainder step y -> phi*y - d in coordinates.
  pure def gStep(p: (int, int), d: int): (int, int) = (p._2 - d, p._1 + p._2)
  pure def gSucc(p: (int, int)): Set[(int, int)] =
    Set(0, 1).map(d => gStep(p, d)).filter(q => gInRange(q))
  pure def gSuccIn(p: (int, int)): Set[(int, int)] = gSucc(p).intersect(gPoints)
  pure def gReach(seeds: Set[(int, int)]): Set[(int, int)] = closure(gSuccIn, seeds, 81)
  pure def gOnCycle(p: (int, int)): bool = gSuccIn(p).exists(q => gReach(Set(q)).contains(p))
  pure val gZero: (int, int) = (0, 0)
  pure val gInv: (int, int) = (-1, 1)
  pure val gOne: (int, int) = (1, 0)
  pure val gPhi: (int, int) = (0, 1)
  pure val gTwoMinusPhi: (int, int) = (2, -1)
  pure val gT: Set[(int, int)] = Set(gZero, gInv, gOne, gPhi)
  pure def gPred(q: (int, int)): Set[(int, int)] = gPoints.filter(p => gSucc(p).contains(q))

  // ---- Metallic carry: beta = (m + sqrt D)/2, D = m^2 + 4, r = beta - m.
  // z = a + b*beta, 2z = (2a + b*m) + b*sqrt D, 2(1 + r) = (2 - m) + sqrt D.
  pure def cIn(m: int, p: (int, int)): bool = all {
    sgn((2 - m) - (2 * p._1 + p._2 * m), 1 - p._2, m * m + 4) >= 0,
    sgn((2 * p._1 + p._2 * m) + (2 - m), p._2 + 1, m * m + 4) >= 0,
  }
  pure def cBox(m: int): Set[(int, int)] = pairs(-(2 * m + 6), 2 * m + 6)
  pure def cStates(m: int): Set[(int, int)] = cBox(m).filter(p => cIn(m, p))
  pure def cStep(m: int, p: (int, int), d: int): (int, int) = (p._2 + d, p._1 + m * p._2)
  pure def digits(m: int): Set[int] = (-m).to(m)
  // Greatest subset in which every state has a successor (bounded rounds).
  pure def cLive(m: int): Set[(int, int)] = {
    val s = cStates(m)
    range(0, s.size()).foldl(s, (live, _) =>
      live.filter(p => digits(m).exists(d => live.contains(cStep(m, p, d)))))
  }
  pure def cReach(m: int): Set[(int, int)] = {
    val live = cLive(m)
    closure(p => digits(m).map(d => cStep(m, p, d)).intersect(live), Set((0, 0)), live.size())
  }
  pure def walk(m: int, ds: List[int]): List[(int, int)] =
    ds.foldl(List((0, 0)), (path, d) => path.append(cStep(m, path[path.length() - 1], d)))
  pure def staysIn(m: int, ds: List[int]): bool = { val s = cStates(m)
    walk(m, ds).foldl(true, (ok, p) => ok and s.contains(p)) }
  pure def sevenStates(m: int): Set[(int, int)] =
    Set((0, 0), (1, 0), (-1, 0), (-m, 1), (1 - m, 1), (m, -1), (m - 1, -1))
}

module GoldenOrbit {
  import BetaNumerationDefinitions.*
  var tick: int
  action init = tick' = 0

  run signCalibrationTest = init.expect(all {
    sgn(1, 0, 5) == 1, sgn(-3, 1, 5) == -1, sgn(-2, 1, 5) == 1,
    sgn(3, -1, 5) == 1, sgn(2, -1, 5) == -1, sgn(0, 0, 5) == 0, sgn(2, -1, 4) == 0,
    gInRange(gInv), gInRange(gPhi), not(gInRange((1, 1))), not(gInRange((-1, 0))),
  })
  run candidateStatesTest = init.expect(
    gPoints.filter(p => gConjSmall(p)) == Set(gZero, gOne, gInv, gPhi, gTwoMinusPhi))
  run cycleStatesTest = init.expect(gPoints.filter(p => gOnCycle(p)) == gT)
  run closedSetTest = init.expect(gT.forall(p => gSucc(p).subseteq(gT)))
  run exactTransitionsTest = init.expect(all {
    gSucc(gZero) == Set(gZero),
    gSucc(gInv) == Set(gOne, gZero),
    gSucc(gOne) == Set(gPhi, gInv),
    gSucc(gPhi) == Set(gPhi),
  })
  run entryTest = init.expect(all {
    gPred(gZero) == Set(gZero, gInv),
    gPred(gPhi) == Set(gOne, gPhi),
  })
  run twoMinusPhiTest = init.expect(all {
    gSucc(gTwoMinusPhi) == Set(gInv),
    not(gOnCycle(gTwoMinusPhi)),
  })
}

module MetallicCarry {
  import BetaNumerationDefinitions.*
  var tick: int
  action init = tick' = 0

  run carryStepCalibrationTest = init.expect(all {
    cStep(1, (0, 0), 1) == (1, 0), cStep(1, (1, 0), -1) == (-1, 1),
    cStep(2, (1, 1), 0) == (1, 3), cIn(1, (0, 0)), not(cIn(1, (2, 0))),
  })
  run everyBoundedStateContinuesTest = init.expect(
    1.to(6).forall(m => cLive(m) == cStates(m)))
  run sevenReachableStatesTest = init.expect(
    1.to(6).forall(m => cReach(m) == sevenStates(m)))
  run collision100Test = init.expect(all {
    staysIn(1, [1, -1, -1, 0, 0, 0]),
    walk(1, [1, -1, -1])[3] == (0, 0),
  })
  run metallicCollisionTest = init.expect(
    // a 0 c ~ (a-1) m (c+1): digit differences (1, -m, -1) return to 0.
    2.to(6).forall(m => staysIn(m, [1, -m, -1, 0, 0]) and walk(m, [1, -m, -1])[3] == (0, 0)))
}

module BetaAdversarial {
  import BetaNumerationDefinitions.*
  var tick: int
  action init = tick' = 0

  // 2 - phi meets the conjugate bound with equality; a stopping proof would admit it.
  run conjugateBoundIsSharpTest = init.expect(all {
    gConjSmall(gTwoMinusPhi),
    sgn(1 - (gTwoMinusPhi._1 + gTwoMinusPhi._2), 1 + gTwoMinusPhi._2, 5) == 0,
  })
  // 1 0^inf against 0^inf: the carry grows and leaves the state set.
  run unboundedCarryRejectedTest = init.expect(all {
    not(staysIn(1, [1, 0, 0, 0, 0, 0])),
    2.to(6).forall(m => not(staysIn(m, [1, 0, 0, 0]))),
  })
  // The greedy-forced digit at 2 - phi is 0; digit 1 leaves [0, phi].
  run forcedDigitTest = init.expect(not(gInRange(gStep(gTwoMinusPhi, 1))))
  // Equal reachable counts are not a vacuous consequence of an empty box.
  run nonVacuousStatesTest = init.expect(1.to(6).forall(m => cStates(m).size() > 7))
}

// ---- KLOSW balanced pairs for phi = sigma_k^2, sigma_k = (1, 0 1^k 2, 0 0 1).
// An independent replay of the closures certified in
// PscVerif.BetaFamilyBalancedPairsData: the seed, the factorisation and the
// closure are recomputed here from the substitution alone. No certificate,
// depth or rank list is imported.
module BalancedPairDefinitions {
  type Pair = (List[int], List[int])

  pure def sigma(k: int, a: int): List[int] =
    if (a == 0) [1]
    else if (a == 1) range(0, k).foldl([0], (w, _) => w.append(1)).append(2)
    else [0, 0, 1]
  pure def phiTable(k: int): List[List[int]] =
    range(0, 3).foldl([], (t, a) => t.append(sigma(k, a).foldl([], (w, b) => w.concat(sigma(k, b)))))
  pure def imgT(t: List[List[int]], w: List[int]): List[int] = w.foldl([], (acc, a) => acc.concat(t[a]))

  // Letter-count difference of one aligned letter pair.
  pure def dv(a: int, b: int): (int, int, int) =
    ((if (a == 0) 1 else 0) - (if (b == 0) 1 else 0),
     (if (a == 1) 1 else 0) - (if (b == 1) 1 else 0),
     (if (a == 2) 1 else 0) - (if (b == 2) 1 else 0))
  pure def balanced(p: Pair): bool =
    p._1.length() == p._2.length() and range(0, p._1.length()).foldl((0, 0, 0), (d, i) =>
      (d._1 + dv(p._1[i], p._2[i])._1, d._2 + dv(p._1[i], p._2[i])._2, d._3 + dv(p._1[i], p._2[i])._3)) == (0, 0, 0)

  // Cut an aligned pair of equal-length words at every index where the
  // prefix letter counts agree: the irreducible balanced factors.
  pure def factors(p: Pair): Set[Pair] =
    range(0, p._1.length()).foldl((Set(), 0, (0, 0, 0)), (st, i) =>
      val e = dv(p._1[i], p._2[i])
      val d = (st._3._1 + e._1, st._3._2 + e._2, st._3._3 + e._3)
      if (d == (0, 0, 0))
        (st._1.union(Set((p._1.slice(st._2, i + 1), p._2.slice(st._2, i + 1)))), i + 1, d)
      else (st._1, st._2, d))._1

  pure def kids(t: List[List[int]], p: Pair): Set[Pair] = factors((imgT(t, p._1), imgT(t, p._2)))

  // Fixed word prefix phi^2(0); y is its first return word to 0.
  pure def fixedPrefix(k: int): List[int] = imgT(phiTable(k), imgT(phiTable(k), [0]))
  pure def firstReturn(k: int): int =
    val u = fixedPrefix(k)
    range(1, u.length()).foldl(0, (j, i) => if (j == 0 and u[i] == 0) i else j)
  pure def seed(k: int): Pair =
    val u = fixedPrefix(k)
    val y = u.slice(1, firstReturn(k))
    ([0].concat(y), y.append(0))

  pure def closeUnder(t: List[List[int]], s: Set[Pair], rounds: int): Set[Pair] =
    range(0, rounds).foldl(s, (g, _) => g.union(g.fold(Set(), (acc, p) => acc.union(kids(t, p)))))
  pure def gamma(k: int, rounds: int): Set[Pair] = closeUnder(phiTable(k), factors(seed(k)), rounds)

  // Pairs of g from which some iterate of the lifted morphism hits a coincidence.
  pure def coincident(t: List[List[int]], g: Set[Pair], rounds: int): Set[Pair] =
    range(0, rounds).foldl(g.filter(p => p._1 == p._2), (r, _) =>
      r.union(g.filter(p => kids(t, p).exists(c => r.contains(c)))))

  // Everything the Lean certificate asserts of the closure, recomputed here:
  // the closure of the seed factors has the stated size, is closed under the
  // lifted morphism (so a further round adds nothing), balanced and coincident.
  pure def certified(k: int, n: int): bool =
    val t = phiTable(k)
    val g = gamma(k, 8)
    all {
      g.size() == n,
      g.forall(p => kids(t, p).subseteq(g)),
      g.forall(p => balanced(p)),
      coincident(t, g, 8) == g,
    }
}

module BalancedPairs {
  import BalancedPairDefinitions.*
  var tick: int
  action init = tick' = 0

  run seedCalibrationTest = init.expect(all {
    sigma(2, 1) == [0, 1, 1, 2],
    phiTable(1) == [[0, 1, 2], [1, 0, 1, 2, 0, 0, 1], [1, 1, 0, 1, 2]],
    seed(2) == ([0, 1, 1, 2, 1], [1, 1, 2, 1, 0]),
    seed(6)._1 == [0, 1, 1, 1, 1, 1, 1, 2, 1],
    factors(([0, 1, 1, 0], [1, 0, 0, 1])) == Set(([0, 1], [1, 0]), ([1, 0], [0, 1])),
  })
  // The closures of the Lean certificates cert2 .. cert6; eight rounds exceed
  // every certificate depth.
  run certificateReplayTest = init.expect(
    [(2, 131), (3, 63), (4, 51), (5, 51), (6, 51)].foldl(true, (ok, c) => ok and certified(c._1, c._2)))
  // A non-coincident pair and an unbalanced pair are refused.
  run refusalNonVacuousTest = init.expect(all {
    coincident(phiTable(2), Set(([0, 1], [1, 0])), 8).size() == 0,
    not(balanced(([0, 1], [1, 1]))),
    not(certified(4, 50)),
  })
}

module BalancedPairFamily {
  import BalancedPairDefinitions.*
  var tick: int
  action init = tick' = 0

  // The 51-pair shape persists beyond the Lean range (finite evidence only).
  run familyBeyondLeanTest = init.expect(7.to(8).forall(k => certified(k, 51)))
}

// ---- k = 1: the 515-pair closure of PscVerif.BetaFamilyBalancedPairsK1Data,
// recomputed from sigma_1 alone. Depth 15 and words of length up to 4872 make the
// round-by-round closure above too slow, so the frontier is expanded instead and
// each pair's children are computed once.
module BalancedPairK1 {
  import BalancedPairDefinitions.*
  var tick: int
  action init = tick' = 0

  // Frontier closure: only the pairs found in the previous round are expanded.
  pure def frontierClose(t: List[List[int]], s: Set[Pair], rounds: int): Set[Pair] =
    range(0, rounds).foldl((s, s), (st, _) =>
      val fresh = st._2.fold(Set(), (acc, p) => acc.union(kids(t, p))).exclude(st._1)
      (st._1.union(fresh), fresh))._1

  // Each pair with its children, computed once and reused.
  pure def withKids(t: List[List[int]], g: Set[Pair]): Set[(Pair, Set[Pair])] = g.map(p => (p, kids(t, p)))

  pure def coincidentWith(ks: Set[(Pair, Set[Pair])], rounds: int): Set[Pair] =
    range(0, rounds).foldl(ks.map(e => e._1).filter(p => p._1 == p._2), (r, _) =>
      r.union(ks.filter(e => e._2.exists(c => r.contains(c))).map(e => e._1)))

  // As `certified`, for the deeper k = 1 closure (depth 15, rank 2): closedness of the
  // returned set shows that 16 frontier rounds reached the fixed point.
  pure def certifiedDeep(k: int, n: int, rounds: int, ranks: int): bool =
    val t = phiTable(k)
    val g = frontierClose(t, factors(seed(k)), rounds)
    val ks = withKids(t, g)
    all {
      g.size() == n,
      ks.forall(e => e._2.subseteq(g)),
      g.forall(p => balanced(p)),
      coincidentWith(ks, ranks) == g,
    }

  run k1ReplayTest = init.expect(certifiedDeep(1, 515, 16, 3))
}
