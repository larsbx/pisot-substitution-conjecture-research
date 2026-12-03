"""Bounded even-incidence rectangle calibration; no governed claim.

Signed letters +/-1..3. All dimensions <=6, modulus <=16 for contraction,
word length <=5 for integral matrices. Fixed domains, no input or randomness.
"""

def check(ok: Bool, label: String) raises:
    if not ok:
        raise Error(label)


def power(b: Int, n: Int) -> Int:
    var p = 1
    for _ in range(n):
        p *= b
    return p


def words(rank: Int, bound: Int, signed: Bool) -> List[List[Int]]:
    var out = List[List[Int]]()
    out.append(List[Int]())
    var base = rank * (2 if signed else 1)
    for n in range(1, bound+1):
        for code in range(power(base,n)):
            var w = List[Int]()
            var x = code
            var valid = True
            for _ in range(n):
                var a = x % base + 1
                x = x // base
                if a > rank:
                    a = -(a-rank)
                if len(w)>0 and w[len(w)-1] == -a:
                    valid = False
                w.append(a)
            if valid:
                out.append(w^)
    return out^


def same(a: List[Int], b: List[Int]) -> Bool:
    if len(a)!=len(b):
        return False
    for i in range(len(a)):
        if a[i]!=b[i]:
            return False
    return True


def part(w: List[Int], start: Int, stop: Int) -> List[Int]:
    var v = List[Int]()
    for i in range(start,stop):
        v.append(w[i])
    return v^


def cat(a: List[Int], b: List[Int]) -> List[Int]:
    var v = a.copy()
    for x in b:
        v.append(x)
    return v^


def inv(w: List[Int]) -> List[Int]:
    var v = List[Int]()
    for j in range(len(w)):
        v.append(-w[len(w)-1-j])
    return v^


def reduce_word(w: List[Int]) -> List[Int]:
    var v = List[Int]()
    for a in w:
        if len(v)>0 and v[len(v)-1]==-a:
            _ = v.pop()
        else:
            v.append(a)
    return v^


def loop(a: List[Int], b: List[Int], c: List[Int], d: List[Int]) -> List[Int]:
    return reduce_word(cat(cat(cat(a,inv(c)),d),inv(b)))


def prefix(a: List[Int], b: List[Int]) -> Int:
    var n = 0
    while n<len(a) and n<len(b) and a[n]==b[n]:
        n += 1
    return n


def factors(a: List[Int], b: List[Int], c: List[Int], d: List[Int]) -> Bool:
    # Maximal common prefix in each row. Equal stripped negative-positive
    # normal forms are exactly the required common suffix pair.
    var i = prefix(a,b)
    var j = prefix(c,d)
    return same(part(a,i,len(a)),part(c,j,len(c))) and same(part(b,i,len(b)),part(d,j,len(d)))


@fieldwise_init
struct Runs(Copyable, Movable):
    var labels: List[Int]
    var exponents: List[Int]


def runs(w: List[Int]) -> Runs:
    var labels = List[Int]()
    var exps = List[Int]()
    for a in w:
        var e = 1 if a>0 else -1
        if len(labels)>0 and labels[len(labels)-1]==abs(a):
            exps[len(exps)-1] += e
        else:
            labels.append(abs(a))
            exps.append(e)
    return Runs(labels^,exps^)


def zero(n: Int) -> List[Int]:
    var v = List[Int]()
    for _ in range(n):
        v.append(0)
    return v^


def eye(n: Int) -> List[Int]:
    var v = zero(n*n)
    for i in range(n):
        v[i*n+i] = 1
    return v^


def generator(labels: List[Int], a: Int) -> List[Int]:
    var n = len(labels)+1
    var v = eye(n)
    for i in range(n-1):
        if labels[i]==abs(a):
            v[i*n+i+1] = 2 if a>0 else -2
    return v^


def mm(a: List[Int], b: List[Int], n: Int, modulus: Int) -> List[Int]:
    var c = zero(n*n)
    for i in range(n):
        for j in range(i,n):
            var x = 0
            for k in range(i,j+1):
                x += a[i*n+k]*b[k*n+j]
            if modulus>0:
                x = ((x%modulus)+modulus)%modulus
            c[i*n+j] = x
    return c^


def matrix(w: List[Int], labels: List[Int], modulus: Int) -> List[Int]:
    var n = len(labels)+1
    var a = eye(n)
    for x in w:
        a = mm(a,generator(labels,x),n,modulus)
    return a^


def magnus(w: List[Int], target: List[Int]) -> Int:
    # Prefix coefficient DP; fresh vector for each factor of the product.
    var coeff = zero(len(target)+1)
    coeff[0] = 1
    for a in w:
        var nxt = coeff.copy()
        for j in range(len(target)):
            for t in range(1,len(target)-j+1):
                if target[j+t-1]!=abs(a) or (a>0 and t>1):
                    break
                var sign = -1 if a<0 and t%2==1 else 1
                nxt[j+t] += sign*coeff[j]
        coeff = nxt^
    return coeff[len(target)]


def separating_depth(v: Int) -> Int:
    var m = 1
    var p = 2
    while p<=abs(v):
        p *= 2
        m += 1
    return m


def depth_ok(a: List[Int], n: Int, d: Int) -> Bool:
    var p = power(2,d)
    for i in range(n):
        for j in range(n):
            if (a[i*n+j]-(1 if i==j else 0))%p!=0:
                return False
    return True


def evaluate(w: List[Int], g: List[List[Int]], n: Int, modulus: Int) -> List[Int]:
    var a = eye(n)
    for x in w:
        var j = 2*(abs(x)-1)+(1 if x<0 else 0)
        a = mm(a,g[j],n,modulus)
    return a^


def refresh(g: List[List[Int]], a: List[Int], b: List[Int], n: Int, modulus: Int) -> List[List[Int]]:
    var h = List[List[Int]]()
    h.append(evaluate(a,g,n,modulus))
    h.append(evaluate(inv(a),g,n,modulus))
    h.append(evaluate(b,g,n,modulus))
    h.append(evaluate(inv(b),g,n,modulus))
    return h^


def even_image(w: List[Int]) -> Bool:
    if len(w)!=2 and len(w)!=4:
        return False
    var a = 0
    for x in w:
        if x==1:
            a += 1
    return a%2==0 and (len(w)-a)%2==0


def detector_cases() raises -> Int:
    var count = 0
    for w in words(3,5,True):
        if len(w)==0:
            continue
        var r = runs(w)
        var e = 1
        for x in r.exponents:
            e *= x
        var top = power(2,len(r.labels))*e
        check(top!=0 and matrix(w,r.labels,0)[len(r.labels)]==top,"matrix detector")
        check(magnus(w,r.labels)==e,"Magnus coefficient")
        check(matrix(w,r.labels,power(2,separating_depth(top)))[len(r.labels)]!=0,"separation")
        count += 1
    return count


def contraction_cases() raises -> List[Int]:
    var images = List[List[Int]]()
    for w in words(2,4,False):
        if even_image(w):
            images.append(w.copy())
    var cases = 0
    var checks = 0
    for a in images:
        for b in images:
            for w in words(2,3,True):
                if len(w)==0:
                    continue
                var r = runs(w)
                var n = len(r.labels)+1
                var m = separating_depth(matrix(w,r.labels,0)[n-1])
                var modulus = power(2,m)
                var g = List[List[Int]]()
                for j in range(1,3):
                    g.append(generator(r.labels,j))
                    g.append(generator(r.labels,-j))
                check(evaluate(w,g,n,modulus)[n-1]!=0,"initial separation")
                for d in range(2,m+1):
                    g = refresh(g,a,b,n,modulus)
                    for h in g:
                        check(depth_ok(h,n,d),"generator contraction")
                    check(depth_ok(evaluate(w,g,n,modulus),n,d),"word contraction")
                    checks += 1
                check(depth_ok(evaluate(w,g,n,modulus),n,m),"eventual kill")
                cases += 1
    var out: List[Int] = [len(images)*len(images),cases,checks]
    return out^


def pad_check(a: List[Int], b: List[Int], c: List[Int], d: List[Int], l: List[Int], m: List[Int], r: List[Int], s: List[Int], w: List[Int], identity: Bool) raises:
    var aa = cat(cat(l,a),r)
    var bb = cat(cat(l,b),s)
    var cc = cat(cat(m,c),r)
    var dd = cat(cat(m,d),s)
    check(same(loop(aa,bb,cc,dd),reduce_word(cat(cat(l,w),inv(l)))),"padding conjugacy")
    check(factors(aa,bb,cc,dd)==identity,"padded factorization")


def rectangle_cases() raises -> List[Int]:
    var all_words = words(2,3,False)
    var tiny = words(2,1,False)
    var total = 0
    var identities = 0
    var yes = 0
    var no = 0
    var p: List[Int] = [1]
    var q: List[Int] = [2]
    var empty = List[Int]()
    for a in all_words:
        for b in all_words:
            for c in all_words:
                for d in all_words:
                    var w = loop(a,b,c,d)
                    var identity = len(w)==0
                    check(factors(a,b,c,d)==identity,"rectangle factorization")
                    total += 1
                    if identity:
                        identities += 1
                        for l in tiny:
                            for m in tiny:
                                for r in tiny:
                                    for s in tiny:
                                        pad_check(a,b,c,d,l,m,r,s,w,True)
                                        yes += 1
                    else:
                        pad_check(a,b,c,d,p,empty,q,p,w,False)
                        no += 1
    var out: List[Int] = [total,identities,yes,no]
    return out^


def controls() raises:
    var w: List[Int] = [1,2]
    var a: List[Int] = [1]
    check(not depth_ok(matrix(w,a,4),2,2),"odd period doubling")
    check(matrix(a,a,2)[1]==0,"small modulus")
    var comm: List[Int] = [1,2,-1,-2]
    var labels: List[Int] = [1,2,1,2]
    var sum1 = 0
    var sum2 = 0
    for x in comm:
        if abs(x)==1:
            sum1 += x
        else:
            sum2 += x // 2
    check(sum1==0 and sum2==0,"commutator abelianization")
    check(magnus(comm,w)==1 and matrix(comm,labels,0)[4]==16,"commutator")
    for z in range(-3,4,3):
        for p in range(4,6):
            for q in range(6,8):
                var l = z-p
                var r = z+q
                check(l+p+q==r,"cut arithmetic")
        var end = 16*z
        check((z<0 and end< -32) or (z>0 and end>32) or (z==0 and end==0),"cut sign")


def replay() raises:
    var t = detector_cases()
    var c = contraction_cases()
    var r = rectangle_cases()
    controls()
    var expected_c: List[Int] = [100,5200,13200]
    var expected_r: List[Int] = [50625,831,67311,49794]
    check(t==4686 and same(c,expected_c) and same(r,expected_r),"calibration count drift")
    print("ternary_matrix_magnus",t)
    print("even_morphisms",c[0])
    print("binary_contraction_cases",c[1])
    print("depth_refreshes",c[2])
    print("rectangles",r[0])
    print("identity_loops",r[1])
    print("identity_padding_assignments",r[2])
    print("nonidentity_padding_controls",r[3])
    print("negative_control_groups",4)
