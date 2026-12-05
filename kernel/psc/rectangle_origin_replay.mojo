"""Exact bounded controls for the rectangle-origin bridge.

This is a finite patch calibration, not a search over the PIP corpus or a
proof of infinite-tail equality. Labels are 1..3, lengths 1..3. A coordinate
is an integer tick; all tiles have integral endpoints, so checking the
labelled placed tile covering each unit cell checks the entire window.
"""

from psc.even_incidence_rectangle import check, same, cat, part, prefix, factors, power

comptime PATCH_CAP = 2048
comptime COORD_CAP = 4096
comptime RAY_TILES = 40

@fieldwise_init
struct Patch(Copyable, Movable):
    var word: List[Int]
    var vertices: List[Int]


def span(w: List[Int], lens: List[Int]) raises -> Int:
    check(len(lens) == 3 and len(w) <= PATCH_CAP, "word/length domain")
    var s = 0
    for a in w:
        check(1 <= a and a <= 3, "label outside ternary alphabet")
        check(1 <= lens[a - 1] and lens[a - 1] <= 3, "nonpositive/out-of-domain length")
        s += lens[a - 1]
    return s


def place(w: List[Int], x: Int, lens: List[Int]) raises -> Patch:
    check(abs(x) <= COORD_CAP, "start outside coordinate bound")
    _ = span(w, lens)
    var v: List[Int] = [x]
    for a in w:
        var y = v[len(v)-1] + lens[a - 1]
        check(abs(y) <= COORD_CAP, "end outside coordinate bound")
        v.append(y)
    return Patch(w.copy(), v^)


def vertex_index(p: Patch, x: Int) -> Int:
    for k in range(len(p.vertices)):
        if p.vertices[k] == x:
            return k
    return -1


def covering(p: Patch, x: Int) raises -> Int:
    for k in range(len(p.word)):
        if p.vertices[k] <= x and x < p.vertices[k+1]:
            return k
    raise Error("point not covered")


def between(p: Patch, a: Int, b: Int) raises -> List[Int]:
    var i = vertex_index(p, a)
    var j = vertex_index(p, b)
    check(i >= 0 and j >= i, "nonvertex/reversed extraction")
    return part(p.word, i, j)


def equal_window(p: Patch, q: Patch, a: Int, b: Int) raises -> Bool:
    check(a <= b and a >= max(p.vertices[0], q.vertices[0]) and
          b <= min(p.vertices[len(p.word)], q.vertices[len(q.word)]),
          "window outside common patch")
    for x in range(a, b):
        var i = covering(p, x)
        var j = covering(q, x)
        if p.word[i] != q.word[j] or p.vertices[i] != q.vertices[j] or p.vertices[i+1] != q.vertices[j+1]:
            return False
    return True


def left_window(p: Patch, q: Patch, z: Int) raises -> Bool:
    return equal_window(p, q, max(p.vertices[0], q.vertices[0]), z)


def right_window(p: Patch, q: Patch, z: Int) raises -> Bool:
    return equal_window(p, q, z, min(p.vertices[len(p.word)], q.vertices[len(q.word)]))


def paired_rays(t: List[Patch], z: Int) raises -> Bool:
    for i in range(2):
        if not left_window(t[2*i], t[2*i+1], z):
            return False
    for j in range(2):
        if not right_window(t[j], t[2+j], z):
            return False
    return True


def substitute(w: List[Int], sigma: List[List[Int]], n: Int) raises -> List[Int]:
    check(1 <= n and n <= 3 and len(sigma) == 3, "invalid power or alphabet")
    var v = w.copy()
    for _ in range(n):
        var next = List[Int]()
        for a in v:
            check(1 <= a and a <= 3 and len(sigma[a-1]) > 0, "invalid image")
            for b in sigma[a-1]:
                check(1 <= b and b <= 3 and len(next) < PATCH_CAP, "invalid/capped image")
                next.append(b)
        v = next^
    return v^


def calibrated_fixed(p: Patch, sigma: List[List[Int]], lens: List[Int], beta: Int, n: Int) raises:
    check(1 <= n and n <= 3 and (beta == 2 or beta == 3) and len(lens) == 3 and len(sigma) == 3,
          "invalid fixed-window domain")
    for a in range(3):
        check(span(sigma[a], lens) == beta * lens[a], "length eigenvector")
    var s = power(beta, n)
    var inflated = place(substitute(p.word, sigma, n), s*p.vertices[0], lens)
    check(equal_window(p, inflated, p.vertices[0], p.vertices[len(p.word)]), "fixed window")


def seam(a: Int, b: Int, lens: List[Int]) raises -> Patch:
    return place(cat(List[Int](length=RAY_TILES, fill=a), List[Int](length=RAY_TILES, fill=b)),
                 -RAY_TILES*lens[a-1], lens)


def centered_defect(a: Int, lens: List[Int]) raises -> Patch:
    var w = List[Int](length=RAY_TILES, fill=3)
    w.append(a)
    return place(cat(w, List[Int](length=RAY_TILES, fill=3)), -2*RAY_TILES-1, lens)


def choose_left(t: List[Patch], i: Int, y: Int) raises -> Int:
    var p = t[2*i].copy()
    var q = t[2*i+1].copy()
    check(left_window(p, q, y), "left tail absent")
    var a = p.vertices[covering(p, min(y, 0)-1)]
    check(a < 0 and vertex_index(q, a) >= 0 and left_window(p, q, a), "left vertex")
    return a


def choose_right(t: List[Patch], j: Int, y: Int) raises -> Int:
    var p = t[j].copy()
    var q = t[2+j].copy()
    check(right_window(p, q, y), "right tail absent")
    var b = p.vertices[covering(p, max(y, 0)+1)+1]
    check(b > 0 and vertex_index(q, b) >= 0 and right_window(p, q, b), "right vertex")
    return b


def padded_words(t: List[Patch], a: List[Int], b: List[Int], sigma: List[List[Int]],
                 lens: List[Int], beta: Int, n: Int) raises -> List[List[Int]]:
    check(len(t) == 4 and len(a) == 2 and len(b) == 2 and 1 <= n and n <= 3 and (beta == 2 or beta == 3),
          "invalid rectangle domain")
    var s = power(beta, n)
    var l = List[List[Int]]()
    var r = List[List[Int]]()
    var u = List[List[Int]]()
    for i in range(2):
        check(a[i] < 0 and left_window(t[2*i], t[2*i+1], a[i]), "negative row cut")
        l.append(between(t[2*i], s*a[i], a[i]))
        check(s*a[i] + span(l[i], lens) == a[i], "left pad span")
    for j in range(2):
        check(b[j] > 0 and right_window(t[j], t[2+j], b[j]), "positive column cut")
        r.append(between(t[j], b[j], s*b[j]))
        check(b[j] + span(r[j], lens) == s*b[j], "right pad span")
    for i in range(2):
        for j in range(2):
            var p = t[2*i+j].copy()
            var w = between(p, a[i], b[j])
            check(a[i] + span(w, lens) == b[j], "middle word span")
            check(same(l[i], between(p, s*a[i], a[i])), "row pad mismatch")
            check(same(r[j], between(p, b[j], s*b[j])), "column pad mismatch")
            var img = substitute(w, sigma, n)
            check(same(img, cat(cat(l[i], w), r[j])), "literal padding")
            check(same(img, between(p, s*a[i], s*b[j])), "inflated placed word")
            u.append(w^)
    return u^


def factored_cut(t: List[Patch], a: List[Int], b: List[Int], u: List[List[Int]],
                 lens: List[Int]) raises -> Int:
    check(factors(u[0], u[1], u[2], u[3]), "literal factorization absent")
    var k0 = prefix(u[0], u[1])
    var k1 = prefix(u[2], u[3])
    var z = a[0] + span(part(u[0], 0, k0), lens)
    check(z == a[1] + span(part(u[2], 0, k1), lens), "row cuts disagree")
    for j in range(2):
        check(z == b[j] - span(part(u[j], k0, len(u[j])), lens), "column cut disagrees")
    for p in t:
        check(vertex_index(p, z) >= 0, "factor cut inside tile")
    check(paired_rays(t, z), "factor cut failed to extend rays")
    return z


def common_period(p: List[Int]) raises -> Int:
    check(len(p) == 4, "four periods required")
    var n = 1
    for k in p:
        check(1 <= k and k <= 4, "period outside fixed positive domain")
        n *= k
    return n


def replay() raises:
    var periods = 0
    for a in range(1, 5):
        for b in range(1, 5):
            for c in range(1, 5):
                for d in range(1, 5):
                    var p: List[Int] = [a,b,c,d]
                    var n = common_period(p)
                    for k in p:
                        check(n > 0 and n % k == 0, "not a common positive period")
                    periods += 1
    var refused = False
    try:
        _ = common_period([0,1,2,3])
    except:
        refused = True
    check(refused, "accepted zero period")

    var lens: List[Int] = [1,2,3]
    var sigma: List[List[Int]] = [[1,1],[2,2],[3,3]]
    var fixed = 0
    for a in range(1,4):
        for b in range(1,4):
            for n in range(1,4):
                calibrated_fixed(seam(a,b,lens), sigma, lens, 2, n)
                fixed += 1
    var rects = 0
    var probes = 0
    for a0 in range(1,4):
        for a1 in range(1,4):
            if a0 == a1:
                continue
            for b0 in range(1,4):
                for b1 in range(1,4):
                    if b0 == b1:
                        continue
                    var t: List[Patch] = [seam(a0,b0,lens), seam(a0,b1,lens), seam(a1,b0,lens), seam(a1,b1,lens)]
                    for mask in range(16):
                        var a: List[Int] = [choose_left(t, 0, -2*(mask%2)), choose_left(t, 1, -2*((mask//2)%2))]
                        var b: List[Int] = [choose_right(t, 0, 2*((mask//4)%2)), choose_right(t, 1, 2*((mask//8)%2))]
                        for n in range(1,4):
                            var u = padded_words(t,a,b,sigma,lens,2,n)
                            check(factored_cut(t,a,b,u,lens) == 0, "wrong origin")
                            for z in range(-3,4):
                                check(paired_rays(t,z) == (z == 0), "nonunique separator")
                                probes += 1
                            # An empty cut word is permitted (a genuine vertex).
                            check(len(between(t[0],a[0],a[0])) == 0, "empty interval")
                            # The two left pads cannot be swapped when the row labels differ.
                            var s = power(2,n)
                            var wrong = between(t[2],s*a[1],a[1])
                            var right = between(t[0],b[0],s*b[0])
                            check(not same(substitute(u[0],sigma,n), cat(cat(wrong,u[0]),right)), "row/column binding")
                            rects += 1
    # Remove the distinct row-pair witness: a positive separator at the
    # right outer endpoints has two empty suffix factors.
    var same_cols: List[Patch] = [seam(1,2,lens),seam(1,2,lens),seam(3,2,lens),seam(3,2,lens)]
    var ac: List[Int] = [choose_left(same_cols,0,0), choose_left(same_cols,1,0)]
    var bc: List[Int] = [choose_right(same_cols,0,0), choose_right(same_cols,1,0)]
    var uc = padded_words(same_cols,ac,bc,sigma,lens,2,1)
    check(bc[0] == bc[1] and factored_cut(same_cols,ac,bc,uc,lens) == bc[0]
          and paired_rays(same_cols,0), "empty suffix/distinctness control")
    # Reducible nonunit control: sigma(1)=313, sigma(2)=323, sigma(3)=333.
    # Determinant 3, but the characteristic polynomial has two roots 1.
    var lens2: List[Int] = [2,2,2]
    var sig2: List[List[Int]] = [[3,1,3],[3,2,3],[3,3,3]]
    var t: List[Patch] = [centered_defect(1,lens2),centered_defect(2,lens2),
                          centered_defect(2,lens2),centered_defect(1,lens2)]
    calibrated_fixed(t[0],sig2,lens2,3,1)
    calibrated_fixed(t[1],sig2,lens2,3,1)
    var a: List[Int] = [choose_left(t,0,-1),choose_left(t,1,-1)]
    var b: List[Int] = [choose_right(t,0,1),choose_right(t,1,1)]
    var u = padded_words(t,a,b,sig2,lens2,3,1)
    check(not factors(u[0],u[1],u[2],u[3]), "reducible control factored")
    var core = padded_words(t,[-1,-1],[1,1],sig2,lens2,3,1)
    check(not factors(core[0],core[1],core[2],core[3]), "branched control factored")
    for i in range(2):
        check(core[2*i][0] != core[2*i+1][0] and core[i][len(core[i])-1] != core[2+i][len(core[2+i])-1],
              "control is not branch-normalized")
    check(vertex_index(t[0],0) < 0 and not paired_rays(t,0), "false origin vertex")
    refused = False
    try:
        _ = between(t[0],0,1)
    except:
        refused = True
    check(refused, "accepted cut inside tile")
    # Remove the distinct column-pair witness: now both prefix factors
    # are empty and the cut is the left endpoint -1 (not the origin).
    var same_rows: List[Patch] = [t[0].copy(),t[1].copy(),t[0].copy(),t[1].copy()]
    var ur = padded_words(same_rows,[-1,-1],[1,1],sig2,lens2,3,1)
    check(factored_cut(same_rows,[-1,-1],[1,1],ur,lens2) == -1
          and paired_rays(same_rows,-3), "empty prefix/distinctness control")
    print("COMMON_POSITIVE_PERIODS", periods)
    print("FIXED_WINDOW_CONTROLS", fixed)
    print("FACTORED_RECTANGLES", rects)
    print("PADDED_CELLS", rects*4)
    print("SEPARATOR_PROBES", probes)
    print("EMPTY_SPANS", rects)
    print("SWAPPED_PAD_REFUSALS", rects)
    print("REDUCIBLE_NONUNIT_BRANCH_CONTROL", 1)
    print("ZERO_PERIOD_AND_INTERIOR_VERTEX_REFUSALS", 2)
    print("EMPTY_FACTOR_AND_DISTINCTNESS_CONTROLS", 2)
